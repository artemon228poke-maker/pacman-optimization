#define GL_SILENCE_DEPRECATION
#include <OpenGL/gl.h>
#include <OpenGL/glu.h>
#include <GLUT/glut.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>


/* ─── константы ─── */
#define TILE   32
#define COLS   21
#define ROWS   21
#define W      (COLS * TILE)
#define H      (ROWS * TILE + 48)
#define FPS    60
#define DOT_R  3
#define BOOST_R 6
#define PI 3.14159265358979323846

#define CIRCLE_SEGMENTS 32
#define GHOST_SEGMENTS 32

static float circle_cos[CIRCLE_SEGMENTS + 1];
static float circle_sin[CIRCLE_SEGMENTS + 1];

static float ghost_cos[GHOST_SEGMENTS + 1];
static float ghost_sin[GHOST_SEGMENTS + 1];

enum { DIR_NONE, DIR_UP, DIR_DOWN, DIR_LEFT, DIR_RIGHT };
enum { BOOST_SLOW, BOOST_DOUBLE, BOOST_INVINCIBLE, BOOST_COUNT };

/* ─── цвет (вместо SDL_Color) ─── */
typedef struct {
    unsigned char r, g, b, a;
} Color;

/* ─── карта ─── */
static int map[ROWS][COLS] = {
    {1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1},
    {1,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,1},
    {1,2,1,1,2,1,1,1,2,1,1,1,2,1,1,1,2,1,1,2,1},
    {1,2,1,1,2,1,1,1,2,1,1,1,2,1,1,1,2,1,1,2,1},
    {1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1},
    {1,2,1,1,2,1,2,1,1,1,1,1,1,1,2,1,2,1,1,2,1},
    {1,2,2,2,2,1,2,2,2,2,1,2,2,2,2,1,2,2,2,2,1},
    {1,1,1,1,2,1,1,1,0,1,1,1,0,1,1,1,2,1,1,1,1},
    {1,1,1,1,2,1,0,0,0,0,0,0,0,0,0,1,2,1,1,1,1},
    {1,1,1,1,2,1,0,1,1,0,0,0,1,1,0,1,2,1,1,1,1},
    {0,0,0,0,2,0,0,1,0,0,0,0,0,1,0,0,2,0,0,0,0},
    {1,1,1,1,2,1,0,1,1,1,1,1,1,1,0,1,2,1,1,1,1},
    {1,1,1,1,2,1,0,0,0,0,0,0,0,0,0,1,2,1,1,1,1},
    {1,1,1,1,2,1,0,1,1,1,1,1,1,1,0,1,2,1,1,1,1},
    {1,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,1},
    {1,2,1,1,2,1,1,1,2,1,1,1,2,1,1,1,2,1,1,2,1},
    {1,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1},
    {1,1,2,1,2,1,2,1,1,1,1,1,1,1,2,1,2,1,2,1,1},
    {1,2,2,2,2,1,2,2,2,2,1,2,2,2,2,1,2,2,2,2,1},
    {1,2,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,2,1},
    {1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1},
};

static int map_orig[ROWS][COLS];

/* список клеток с обычными точками */
typedef struct {
    int row, col;
} Dot;

static Dot dots[ROWS * COLS];
static int dot_index[ROWS][COLS];
static int dot_count;
static GLuint wall_list;

/* ─── структуры ─── */
typedef struct {
    float x, y;
    int dir, next_dir;
    float speed;
} Player;

typedef struct {
    float x, y;
    int dir;
    float speed;
    Color color;
    int in_box;
    float release_timer;
    int last_decision_col;
    int last_decision_row;
} Ghost;

typedef struct {
    int row, col;
    int type;
    int active;
} Boost;

/* ─── глобальное состояние ─── */
static Player pac;
static Ghost  ghosts[4];
static Boost  boosts[3];
static int    score       = 0;
static int    dots_left   = 0;
static int    lives       = 3;
static int    game_over   = 0;
static int    you_win     = 0;
static float  slow_timer      = 0;
static float  double_timer    = 0;
static float  invincible_timer = 0;
static int    g_ticks     = 0;          /* счётчик кадров для анимации */

/* переменные для замеров производительности */
#define BENCH_WARMUP 60
#define BENCH_FRAMES 600
static int bench_mode = 0;
static int bench_frame = 0;
static int bench_measure = 0;
static double bench_update_sum = 0;
static double bench_draw_sum = 0;
static double bench_swap_sum = 0;
static double bench_wall_start = 0;
static double bench_cpu_start = 0;

/* получаем текущее время в секундах */
static double now_seconds(clockid_t clock_id) {
    struct timespec t;
    clock_gettime(clock_id, &t);
    return (double)t.tv_sec + (double)t.tv_nsec / 1000000000.0;
}

/* ═══════════════════════════════════════════════════════════
   ВСПОМОГАТЕЛЬНЫЕ ФУНКЦИИ (логика — без изменений)
   ═══════════════════════════════════════════════════════════ */

static int is_wall(int col, int row) {
    if (row < 0 || row >= ROWS || col < 0 || col >= COLS) return 0;
    return map[row][col] == 1;
}

static int can_move_tile(int tile_col, int tile_row, int dir) {
    int nc = tile_col, nr = tile_row;
    switch (dir) {
        case DIR_UP:    nr--; break;
        case DIR_DOWN:  nr++; break;
        case DIR_LEFT:  nc--; break;
        case DIR_RIGHT: nc++; break;
        default: return 0;
    }
    if (nc < 0 || nc >= COLS) return 1;
    if (nr < 0 || nr >= ROWS) return 1;
    return !is_wall(nc, nr);
}

static int near_tile_center(float pixel_pos, float speed) {
    float center = roundf(pixel_pos / TILE) * TILE;
    float diff   = fabsf(pixel_pos - center);
    return diff <= speed;
}

static float snap_to_tile(float pixel_pos) {
    return roundf(pixel_pos / TILE) * TILE;
}

static int pixel_to_tile(float pixel_pos) {
    return (int)roundf(pixel_pos / TILE);
}

/* ─── размещение бустов ─── */
static void place_boosts(void) {
    int placed = 0, attempts = 0;
    while (placed < 3 && attempts < 10000) {
        int r = rand() % ROWS;
        int c = rand() % COLS;
        if (map[r][c] == 2) {
            boosts[placed].row    = r;
            boosts[placed].col    = c;
            boosts[placed].type   = placed;
            boosts[placed].active = 1;
            map[r][c] = 3;
            placed++;
        }
        attempts++;
    }
}

/* ─── инициализация ─── */
/* собираем точки в отдельный массив после расстановки бустов */
static void init_dots(void) {
    dot_count = 0;
    for (int r = 0; r < ROWS; r++) {
        for (int c = 0; c < COLS; c++) {
            dot_index[r][c] = -1;
            if (map[r][c] == 2) {
                dot_index[r][c] = dot_count;
                dots[dot_count++] = (Dot){r, c};
            }
        }
    }
}

/* удаляем точку не сдвигая весь массив */
static void remove_dot(int r, int c) {
    int i = dot_index[r][c];
    if (i < 0) return;

    /* ставим последнюю точку на место съеденной */
    dot_count--;
    if (i != dot_count) {
        dots[i] = dots[dot_count];
        dot_index[dots[i].row][dots[i].col] = i;
    }
    dot_index[r][c] = -1;
}

static void init_trig_tables(void) {
    for (int i = 0; i <= CIRCLE_SEGMENTS; i++) {
        float a = 2.0f * (float)PI * i / CIRCLE_SEGMENTS;
        circle_cos[i] = cosf(a);
        circle_sin[i] = sinf(a);
    }

    for (int i = 0; i <= GHOST_SEGMENTS; i++) {
        float a = (float)PI * i / GHOST_SEGMENTS;
        ghost_cos[i] = cosf(a);
        ghost_sin[i] = sinf(a);
    }
}

static void init_game(void) {
    memcpy(map, map_orig, sizeof(map));

    pac.x = 10.0f * TILE;  pac.y = 16.0f * TILE;
    pac.dir = DIR_NONE;     pac.next_dir = DIR_NONE;
    pac.speed = 2.0f;

    Color gcols[4] = {
        {255,   0,   0, 255},
        {255, 105, 180, 255},
        {  0, 255, 255, 255},
        {255, 165,   0, 255}
    };
    for (int i = 0; i < 4; i++) {
        ghosts[i].x     = (9.0f + i) * TILE;
        ghosts[i].y     = 10.0f * TILE;
        ghosts[i].dir   = DIR_UP;
        ghosts[i].speed = 1.5f;
        ghosts[i].color = gcols[i];
        ghosts[i].in_box = 1;
        ghosts[i].release_timer    = 2.0f + i * 2.0f;
        ghosts[i].last_decision_col = -1;
        ghosts[i].last_decision_row = -1;
    }

    score = 0;  dots_left = 0;
    game_over = 0;  you_win = 0;
    slow_timer = 0; double_timer = 0; invincible_timer = 0;
    lives = 3;

    place_boosts();
    init_dots();

    for (int r = 0; r < ROWS; r++)
        for (int c = 0; c < COLS; c++)
            if (map[r][c] == 2 || map[r][c] == 3) dots_left++;
}

static void respawn_pac(void) {
    pac.x = 10.0f * TILE;  pac.y = 16.0f * TILE;
    pac.dir = DIR_NONE;     pac.next_dir = DIR_NONE;

    for (int i = 0; i < 4; i++) {
        ghosts[i].x = (9.0f + i) * TILE;
        ghosts[i].y = 10.0f * TILE;
        ghosts[i].dir = DIR_UP;
        ghosts[i].in_box = 1;
        ghosts[i].release_timer    = 2.0f + i * 2.0f;
        ghosts[i].last_decision_col = -1;
        ghosts[i].last_decision_row = -1;
    }
}

/* ─── ИИ призраков ─── */
static void ghost_choose_dir(Ghost *g) {
    int tc = pixel_to_tile(g->x);
    int tr = pixel_to_tile(g->y);

    int reverse = DIR_NONE;
    switch (g->dir) {
        case DIR_UP:    reverse = DIR_DOWN;  break;
        case DIR_DOWN:  reverse = DIR_UP;    break;
        case DIR_LEFT:  reverse = DIR_RIGHT; break;
        case DIR_RIGHT: reverse = DIR_LEFT;  break;
    }

    int dirs[4] = { DIR_UP, DIR_DOWN, DIR_LEFT, DIR_RIGHT };
    int options[4], n = 0;

    for (int i = 0; i < 4; i++) {
        if (dirs[i] == reverse) continue;
        if (can_move_tile(tc, tr, dirs[i]))
            options[n++] = dirs[i];
    }

    if (n == 0) {
        if (reverse != DIR_NONE && can_move_tile(tc, tr, reverse))
            g->dir = reverse;
        else {
            for (int i = 0; i < 4; i++)
                if (can_move_tile(tc, tr, dirs[i])) { g->dir = dirs[i]; return; }
            g->dir = DIR_NONE;
        }
        return;
    }
    if (n == 1) { g->dir = options[0]; return; }

    int   best = options[0];
    float best_dist = 1e9f;
    for (int i = 0; i < n; i++) {
        float nx = (float)tc * TILE, ny = (float)tr * TILE;
        switch (options[i]) {
            case DIR_UP:    ny -= TILE; break;
            case DIR_DOWN:  ny += TILE; break;
            case DIR_LEFT:  nx -= TILE; break;
            case DIR_RIGHT: nx += TILE; break;
        }
        float dx = pac.x - nx, dy = pac.y - ny;
        float dist = dx*dx + dy*dy;
        if (invincible_timer > 0) dist = -dist;
        if (dist < best_dist) { best_dist = dist; best = options[i]; }
    }

    if ((rand() % 100) < 70) g->dir = best;
    else                      g->dir = options[rand() % n];
}

static void move_entity(float *x, float *y, int dir, float speed) {
    switch (dir) {
        case DIR_UP:    *y -= speed; break;
        case DIR_DOWN:  *y += speed; break;
        case DIR_LEFT:  *x -= speed; break;
        case DIR_RIGHT: *x += speed; break;
    }
}

/* ─── обновление ─── */
static void update(float dt) {
    if (game_over || you_win) return;

    if (slow_timer > 0)       slow_timer -= dt;
    if (double_timer > 0)     double_timer -= dt;
    if (invincible_timer > 0) invincible_timer -= dt;

    int pac_aligned = near_tile_center(pac.x, pac.speed)
                   && near_tile_center(pac.y, pac.speed);

    if (pac_aligned) {
        int tc = pixel_to_tile(pac.x), tr = pixel_to_tile(pac.y);
        if (pac.next_dir != DIR_NONE && can_move_tile(tc, tr, pac.next_dir)) {
            pac.x = snap_to_tile(pac.x);
            pac.y = snap_to_tile(pac.y);
            pac.dir = pac.next_dir;
            pac.next_dir = DIR_NONE;
        }
        tc = pixel_to_tile(pac.x); tr = pixel_to_tile(pac.y);
        if (pac.dir != DIR_NONE && !can_move_tile(tc, tr, pac.dir)) {
            pac.x = snap_to_tile(pac.x);
            pac.y = snap_to_tile(pac.y);
            pac.dir = DIR_NONE;
        }
    }

    if (pac.dir != DIR_NONE) {
        move_entity(&pac.x, &pac.y, pac.dir, pac.speed);
        if (pac.dir == DIR_LEFT || pac.dir == DIR_RIGHT)
            pac.y = snap_to_tile(pac.y);
        else
            pac.x = snap_to_tile(pac.x);
    }

    if (pac.x < -TILE) pac.x = (float)(W - 1);
    if (pac.x > W)     pac.x = (float)(-TILE + 1);

    int eat_c = pixel_to_tile(pac.x), eat_r = pixel_to_tile(pac.y);
    if (eat_c >= 0 && eat_c < COLS && eat_r >= 0 && eat_r < ROWS) {
        if (map[eat_r][eat_c] == 2) {
            remove_dot(eat_r, eat_c);
            map[eat_r][eat_c] = 0;
            score += (double_timer > 0) ? 20 : 10;
            dots_left--;
        }
        if (map[eat_r][eat_c] == 3) {
            map[eat_r][eat_c] = 0;
            dots_left--;
            for (int i = 0; i < 3; i++) {
                if (boosts[i].active && boosts[i].row == eat_r && boosts[i].col == eat_c) {
                    boosts[i].active = 0;
                    switch (boosts[i].type) {
                        case BOOST_SLOW:       slow_timer       = 8.0f;  break;
                        case BOOST_DOUBLE:     double_timer     = 10.0f; break;
                        case BOOST_INVINCIBLE: invincible_timer = 7.0f;  break;
                    }
                    score += 50;
                    break;
                }
            }
        }
        if (dots_left <= 0) you_win = 1;
    }

    for (int i = 0; i < 4; i++) {
        Ghost *g = &ghosts[i];
        if (g->in_box) {
            g->release_timer -= dt;
            if (g->release_timer <= 0) {
                g->in_box = 0;
                g->x = 10.0f * TILE;  g->y = 8.0f * TILE;
                g->dir = DIR_LEFT;
                g->last_decision_col = -1;
                g->last_decision_row = -1;
            }
            continue;
        }

        float gspd = g->speed;
        if (slow_timer > 0) gspd *= 0.5f;

        int ga = near_tile_center(g->x, gspd) && near_tile_center(g->y, gspd);
        if (ga) {
            int gtc = pixel_to_tile(g->x), gtr = pixel_to_tile(g->y);
            if (gtc != g->last_decision_col || gtr != g->last_decision_row) {
                g->x = snap_to_tile(g->x);
                g->y = snap_to_tile(g->y);
                g->last_decision_col = gtc;
                g->last_decision_row = gtr;
                ghost_choose_dir(g);
                if (g->dir == DIR_NONE || !can_move_tile(gtc, gtr, g->dir)) {
                    int dirs[4] = {DIR_UP,DIR_DOWN,DIR_LEFT,DIR_RIGHT};
                    g->dir = DIR_NONE;
                    for (int d = 0; d < 4; d++)
                        if (can_move_tile(gtc, gtr, dirs[d])) { g->dir = dirs[d]; break; }
                }
            }
        }

        if (g->dir == DIR_NONE) continue;

        float ox = g->x, oy = g->y;
        move_entity(&g->x, &g->y, g->dir, gspd);
        if (g->dir == DIR_LEFT || g->dir == DIR_RIGHT) g->y = snap_to_tile(g->y);
        else                                            g->x = snap_to_tile(g->x);

        {
            int ntc = pixel_to_tile(g->x), ntr = pixel_to_tile(g->y);
            if (ntc >= 0 && ntc < COLS && ntr >= 0 && ntr < ROWS && is_wall(ntc, ntr)) {
                g->x = snap_to_tile(ox);
                g->y = snap_to_tile(oy);
                g->last_decision_col = -1;
                g->last_decision_row = -1;
            }
        }

        if (g->x < -TILE) g->x = (float)(W - 1);
        if (g->x > W)     g->x = (float)(-TILE + 1);

        float dx = pac.x - g->x, dy = pac.y - g->y;
        float cd = TILE * 0.6f;
        if (dx*dx + dy*dy < cd*cd) {
            if (invincible_timer > 0) {
                g->in_box = 1;
                g->release_timer = 5.0f;
                g->x = (9.0f + i) * TILE;
                g->y = 10.0f * TILE;
                g->last_decision_col = -1;
                g->last_decision_row = -1;
                score += 200;
            } else {
                lives--;
                if (lives <= 0) game_over = 1;
                else            respawn_pac();
                return;
            }
        }
    }
}

/*
   ГРАФИКА — OpenGL / GLUT
  */

static void gl_set_color(Color c) {
    glColor4ub(c.r, c.g, c.b, c.a);
}

static void gl_fill_rect(int x, int y, int w, int h, Color c) {
    gl_set_color(c);
    glBegin(GL_QUADS);
        glVertex2i(x,     y);
        glVertex2i(x + w, y);
        glVertex2i(x + w, y + h);
        glVertex2i(x,     y + h);
    glEnd();
}

static void gl_fill_circle(int cx, int cy, int rad, Color c) {
    gl_set_color(c);

    glBegin(GL_TRIANGLE_FAN);
        glVertex2i(cx, cy);

        for (int i = 0; i <= CIRCLE_SEGMENTS; i++) {
            glVertex2f(
                cx + circle_cos[i] * rad,
                cy + circle_sin[i] * rad
            );
        }
    glEnd();
}

/* Пакман с анимированным ртом */
static void gl_draw_pacman(int cx, int cy, int rad, int dir, Color col) {
    float mouth = (float)(25.0 + 20.0 * fabs(sin(g_ticks / 8.0)));
    float mouth_half = mouth * 0.5f;

    float base_angle = 0;
    switch (dir) {
        case DIR_RIGHT: base_angle = 0;   break;
        case DIR_UP:    base_angle = 90;  break;
        case DIR_LEFT:  base_angle = 180; break;
        case DIR_DOWN:  base_angle = 270; break;
        default:        base_angle = 0;   break;
    }

    float start = base_angle + mouth_half;
    float end   = base_angle + 360.0f - mouth_half;

    gl_set_color(col);
    int segments = 40;
    glBegin(GL_TRIANGLE_FAN);
        glVertex2i(cx, cy);
        for (int i = 0; i <= segments; i++) {
            float a = start + (end - start) * i / segments;
            float ar = a * PI / 180.0f;
            glVertex2f(cx + cosf(ar) * rad, cy - sinf(ar) * rad);
        }
    glEnd();

    /* глаз */
    int ex = cx, ey = cy - 6;
    switch (dir) {
        case DIR_RIGHT: ex = cx + 4; break;
        case DIR_LEFT:  ex = cx - 4; break;
        case DIR_UP:    ey = cy - 8; break;
        case DIR_DOWN:  ey = cy - 2; break;
        default:        ex = cx + 4; break;
    }
    Color black = {0, 0, 0, 255};
    gl_fill_circle(ex, ey, 2, black);
}

/* Призрак */
static void gl_draw_ghost(int cx, int cy, int rad, Color col) {
    /* верхний полукруг */
    gl_set_color(col);
    glBegin(GL_TRIANGLE_FAN);
        glVertex2i(cx, cy - 2);
        for (int i = 0; i <= GHOST_SEGMENTS; i++) {
            glVertex2f(
                cx + ghost_cos[i] * rad,
                cy - 2 - ghost_sin[i] * rad
            );
        }
    glEnd();

    /* прямоугольное тело */
    gl_fill_rect(cx - rad, cy - 2, rad * 2, rad, col);

    /* волнистый низ */
    gl_set_color(col);
    int bot = cy - 2 + rad;
    glBegin(GL_QUAD_STRIP);
    for (int x = cx - rad; x <= cx + rad; x++) {
        float wave = 3.0f * sinf((x + g_ticks * 2.0f) * 0.5f);
        int wv = (wave > 0) ? (int)wave : 0;
        glVertex2i(x, bot);
        glVertex2i(x, bot + wv);
    }
    glEnd();

    /* глаза */
    Color white = {255, 255, 255, 255};
    Color black = {0, 0, 0, 255};
    gl_fill_circle(cx - 5, cy - 5, 4, white);
    gl_fill_circle(cx + 5, cy - 5, 4, white);

    int px = 0, py = 0;
    if (pac.x < (float)(cx - TILE/2)) px = -2;
    else if (pac.x > (float)(cx - TILE/2)) px = 2;
    if (pac.y < (float)(cy - TILE/2)) py = -2;
    else if (pac.y > (float)(cy - TILE/2)) py = 2;
    gl_fill_circle(cx - 5 + px, cy - 5 + py, 2, black);
    gl_fill_circle(cx + 5 + px, cy - 5 + py, 2, black);
}

/* 7-сегментная цифра */
static void draw_7seg_digit(int x, int y, int digit, Color dc) {
    int segs[10][7] = {
        {1,1,1,0,1,1,1}, {0,0,1,0,0,1,0}, {1,0,1,1,1,0,1},
        {1,0,1,1,0,1,1}, {0,1,1,1,0,1,0}, {1,1,0,1,0,1,1},
        {1,1,0,1,1,1,1}, {1,0,1,0,0,1,0}, {1,1,1,1,1,1,1},
        {1,1,1,1,0,1,1},
    };
    if (digit < 0 || digit > 9) return;
    int *s = segs[digit];
    if (s[0]) gl_fill_rect(x,     y,      7, 2, dc);
    if (s[1]) gl_fill_rect(x,     y,      2, 7, dc);
    if (s[2]) gl_fill_rect(x + 5, y,      2, 7, dc);
    if (s[3]) gl_fill_rect(x,     y + 5,  7, 2, dc);
    if (s[4]) gl_fill_rect(x,     y + 6,  2, 7, dc);
    if (s[5]) gl_fill_rect(x + 5, y + 6,  2, 7, dc);
    if (s[6]) gl_fill_rect(x,     y + 11, 7, 2, dc);
}

/* Рисование текста GAME OVER / YOU WIN через прямоугольники */
static void draw_game_over_banner(void) {
    Color bg = {200, 0, 0, 180};
    gl_fill_rect(W/2 - 120, H/2 - 40, 240, 80, bg);

    Color wh = {255, 255, 255, 255};
    int bx = W/2 - 90, by = H/2 - 20;

    /* G */
    gl_fill_rect(bx, by, 18, 3, wh);
    gl_fill_rect(bx, by, 3, 28, wh);
    gl_fill_rect(bx, by+25, 18, 3, wh);
    gl_fill_rect(bx+15, by+13, 3, 15, wh);
    gl_fill_rect(bx+8, by+13, 10, 3, wh);
    bx += 24;
    /* A */
    gl_fill_rect(bx, by, 18, 3, wh);
    gl_fill_rect(bx, by, 3, 28, wh);
    gl_fill_rect(bx+15, by, 3, 28, wh);
    gl_fill_rect(bx, by+13, 18, 3, wh);
    bx += 24;
    /* M */
    gl_fill_rect(bx, by, 3, 28, wh);
    gl_fill_rect(bx+15, by, 3, 28, wh);
    gl_fill_rect(bx+7, by+5, 3, 23, wh);
    gl_fill_rect(bx, by, 18, 3, wh);
    bx += 24;
    /* E */
    gl_fill_rect(bx, by, 18, 3, wh);
    gl_fill_rect(bx, by, 3, 28, wh);
    gl_fill_rect(bx, by+13, 12, 3, wh);
    gl_fill_rect(bx, by+25, 18, 3, wh);
    bx += 28;
    /* O */
    gl_fill_rect(bx, by, 18, 3, wh);
    gl_fill_rect(bx, by, 3, 28, wh);
    gl_fill_rect(bx+15, by, 3, 28, wh);
    gl_fill_rect(bx, by+25, 18, 3, wh);
    bx += 24;
    /* V */
    gl_fill_rect(bx, by, 3, 20, wh);
    gl_fill_rect(bx+15, by, 3, 20, wh);
    gl_fill_rect(bx+3, by+20, 3, 8, wh);
    gl_fill_rect(bx+12, by+20, 3, 8, wh);
    gl_fill_rect(bx+6, by+25, 6, 3, wh);
    bx += 24;
    /* E */
    gl_fill_rect(bx, by, 18, 3, wh);
    gl_fill_rect(bx, by, 3, 28, wh);
    gl_fill_rect(bx, by+13, 12, 3, wh);
    gl_fill_rect(bx, by+25, 18, 3, wh);
    bx += 24;
    /* R */
    gl_fill_rect(bx, by, 18, 3, wh);
    gl_fill_rect(bx, by, 3, 28, wh);
    gl_fill_rect(bx+15, by, 3, 13, wh);
    gl_fill_rect(bx, by+13, 18, 3, wh);
    gl_fill_rect(bx+10, by+16, 3, 12, wh);
}

static void draw_you_win_banner(void) {
    Color bg = {0, 150, 0, 180};
    gl_fill_rect(W/2 - 100, H/2 - 30, 200, 60, bg);

    Color wh = {255, 255, 255, 255};
    int bx = W/2 - 80, by = H/2 - 15;

    /* Y */
    gl_fill_rect(bx, by, 3, 12, wh);
    gl_fill_rect(bx+15, by, 3, 12, wh);
    gl_fill_rect(bx+7, by+12, 3, 16, wh);
    bx += 24;
    /* O */
    gl_fill_rect(bx, by, 18, 3, wh);
    gl_fill_rect(bx, by, 3, 28, wh);
    gl_fill_rect(bx+15, by, 3, 28, wh);
    gl_fill_rect(bx, by+25, 18, 3, wh);
    bx += 24;
    /* U */
    gl_fill_rect(bx, by, 3, 28, wh);
    gl_fill_rect(bx+15, by, 3, 28, wh);
    gl_fill_rect(bx, by+25, 18, 3, wh);
    bx += 28;
    /* W */
    gl_fill_rect(bx, by, 3, 28, wh);
    gl_fill_rect(bx+15, by, 3, 28, wh);
    gl_fill_rect(bx+7, by+10, 3, 18, wh);
    gl_fill_rect(bx, by+25, 18, 3, wh);
    bx += 24;
    /* I */
    gl_fill_rect(bx+7, by, 3, 28, wh);
    bx += 18;
    /* N */
    gl_fill_rect(bx, by, 3, 28, wh);
    gl_fill_rect(bx+15, by, 3, 28, wh);
    gl_fill_rect(bx, by, 18, 3, wh);
}

/* ─── основной рендер ─── */
/* стены не меняются поэтому записываем их отрисовку один раз */
static void init_walls(void) {
    Color wall_col = {33, 33, 222, 255};
    Color dark = {20, 20, 150, 255};

    wall_list = glGenLists(1);
    if (wall_list == 0) {
        fprintf(stderr, "could not create wall list\n");
        exit(1);
    }
    glNewList(wall_list, GL_COMPILE);
    for (int r = 0; r < ROWS; r++) {
        for (int c = 0; c < COLS; c++) {
            if (map_orig[r][c] != 1) continue;
            int x = c * TILE, y = r * TILE;
            gl_fill_rect(x, y, TILE, TILE, wall_col);
            gl_fill_rect(x + 2, y + 2, TILE - 4, TILE - 4, dark);
        }
    }
    glEndList();
}

static void render(void) {
    double start = 0;
    if (bench_measure) start = now_seconds(CLOCK_MONOTONIC);

    glClearColor(0, 0, 0, 1);
    glClear(GL_COLOR_BUFFER_BIT);

    /* стены уже записаны в список команд opengl */
    glCallList(wall_list);

    /* рисуем только те точки которые еще остались */
    Color dot_col = {255, 255, 200, 255};
    for (int i = 0; i < dot_count; i++) {
        int x = dots[i].col * TILE + TILE/2;
        int y = dots[i].row * TILE + TILE/2;
        gl_fill_circle(x, y, DOT_R, dot_col);
    }

    /* бусты хранятся отдельно и меняют размер со временем */
    for (int i = 0; i < 3; i++) {
        if (!boosts[i].active) continue;
        int r = boosts[i].row, c = boosts[i].col;
        if (map[r][c] != 3) continue;
        Color bc = {255, 255, 255, 255};
        switch (boosts[i].type) {
            case BOOST_SLOW:       bc = (Color){0, 200, 255, 255}; break;
            case BOOST_DOUBLE:     bc = (Color){255, 215, 0, 255}; break;
            case BOOST_INVINCIBLE: bc = (Color){0, 255, 100, 255}; break;
        }
        int pulse = (int)(6 + 3 * sin(g_ticks / 12.0));
        gl_fill_circle(c * TILE + TILE/2, r * TILE + TILE/2, pulse, bc);
    }

    /* пакман */
    {
        Color yel = {255, 255, 0, 255};
        int cx = (int)pac.x + TILE/2;
        int cy = (int)pac.y + TILE/2;
        int rad = TILE/2 - 2;

        if (invincible_timer > 0) {
            Color glow = {0, 255, 100, 80};
            gl_fill_circle(cx, cy, rad + 5, glow);
        }

        int draw_dir = (pac.dir == DIR_NONE) ? DIR_RIGHT : pac.dir;
        gl_draw_pacman(cx, cy, rad, draw_dir, yel);
    }

    /* призраки */
    for (int i = 0; i < 4; i++) {
        Ghost *g = &ghosts[i];
        if (g->in_box) continue;

        int cx = (int)g->x + TILE/2;
        int cy = (int)g->y + TILE/2;
        int rad = TILE/2 - 2;

        Color col = g->color;
        if (invincible_timer > 0) {
            if (invincible_timer < 2.0f && ((int)(invincible_timer * 5) % 2))
                col = (Color){255, 255, 255, 255};
            else
                col = (Color){50, 50, 200, 255};
        }
        gl_draw_ghost(cx, cy, rad, col);
    }

    /* HUD */
    int hud_y = ROWS * TILE + 4;
    {
        Color wh  = {255, 255, 255, 255};
        Color yel = {255, 255, 0, 255};
        gl_fill_circle(12, hud_y + 7, 6, yel);
        char sstr[16];
        snprintf(sstr, sizeof(sstr), "%06d", score);
        for (int d = 0; d < 6; d++)
            draw_7seg_digit(24 + d * 10, hud_y, sstr[d] - '0', wh);
    }
    for (int i = 0; i < lives; i++) {
        Color yel = {255, 255, 0, 255};
        gl_fill_circle(W - 30 - i * 24, hud_y + 7, 8, yel);
    }
    {
        int bx = W/2 - 60;
        if (slow_timer > 0) {
            Color c = {0, 200, 255, 255};
            gl_fill_rect(bx, hud_y + 2, (int)(30.0f * (slow_timer / 8.0f)), 10, c);
            bx += 36;
        }
        if (double_timer > 0) {
            Color c = {255, 215, 0, 255};
            gl_fill_rect(bx, hud_y + 2, (int)(30.0f * (double_timer / 10.0f)), 10, c);
            bx += 36;
        }
        if (invincible_timer > 0) {
            Color c = {0, 255, 100, 255};
            gl_fill_rect(bx, hud_y + 2, (int)(30.0f * (invincible_timer / 7.0f)), 10, c);
        }
    }

    if (game_over) draw_game_over_banner();
    if (you_win)   draw_you_win_banner();

    /* отдельно измеряем отрисовку и смену буферов */
    if (bench_measure) {
        double draw_end = now_seconds(CLOCK_MONOTONIC);
        bench_draw_sum += draw_end - start;
        glutSwapBuffers();
        bench_swap_sum += now_seconds(CLOCK_MONOTONIC) - draw_end;
    } else {
        glutSwapBuffers();
    }
}

/* в режиме замеров кадры рисуются из функции таймера */
static void on_display(void) {
    if (!bench_mode) render();
}

/* выводим среднее время на кадр и время работы процессора */
static void print_bench(void) {
    double wall = now_seconds(CLOCK_MONOTONIC) - bench_wall_start;
    double cpu = now_seconds(CLOCK_PROCESS_CPUTIME_ID) - bench_cpu_start;

    printf("frames,update_us,draw_us,swap_us,wall_s,cpu_s,cpu_percent,score,lives,dots_left\n");
    printf("%d,%.3f,%.3f,%.3f,%.6f,%.6f,%.2f,%d,%d,%d\n",
           BENCH_FRAMES,
           bench_update_sum * 1000000.0 / BENCH_FRAMES,
           bench_draw_sum * 1000000.0 / BENCH_FRAMES,
           bench_swap_sum * 1000000.0 / BENCH_FRAMES,
           wall, cpu, cpu * 100.0 / wall, score, lives, dots_left);
    fflush(stdout);
}

/* запускаем одинаковое движение для всех версий игры */
static void bench_step(void) {
    static const int dirs[] = {DIR_RIGHT, DIR_UP, DIR_LEFT, DIR_DOWN};

    /* первые кадры нужны для прогрева и не входят в замеры */
    bench_measure = bench_frame >= BENCH_WARMUP;
    if (bench_frame == BENCH_WARMUP) {
        bench_wall_start = now_seconds(CLOCK_MONOTONIC);
        bench_cpu_start = now_seconds(CLOCK_PROCESS_CPUTIME_ID);
    }

    /* перезапускаем игру если она закончилась раньше теста */
    if (game_over || you_win) init_game();

    /* раз в 60 кадров меняем направление движения */
    if (bench_frame % 60 == 0)
        pac.next_dir = dirs[(bench_frame / 60) % 4];

    g_ticks++;
    double start = 0;
    if (bench_measure) start = now_seconds(CLOCK_MONOTONIC);
    update(1.0f / FPS);
    if (bench_measure)
        bench_update_sum += now_seconds(CLOCK_MONOTONIC) - start;

    /* рисуем ровно один кадр после каждого обновления */
    render();
    bench_measure = 0;
    bench_frame++;

    if (bench_frame == BENCH_WARMUP + BENCH_FRAMES) {
        print_bench();
        exit(0);
    }
}

static void on_timer(int value) {
    (void)value;
    if (bench_mode) {
        bench_step();
    } else {
        g_ticks++;
        update(1.0f / FPS);
        glutPostRedisplay();
    }
    glutTimerFunc(1000 / FPS, on_timer, 0);
}

static void on_key_down(unsigned char key, int mx, int my) {
    (void)mx; (void)my;
    if (bench_mode) return;
    switch (key) {
        case 'w': case 'W': pac.next_dir = DIR_UP;    break;
        case 's': case 'S': pac.next_dir = DIR_DOWN;  break;
        case 'a': case 'A': pac.next_dir = DIR_LEFT;  break;
        case 'd': case 'D': pac.next_dir = DIR_RIGHT; break;
        case 'r': case 'R': init_game(); break;
        case 27: exit(0); break;                       /* Esc */
    }
}

static void on_special_key(int key, int mx, int my) {
    (void)mx; (void)my;
    if (bench_mode) return;
    switch (key) {
        case GLUT_KEY_UP:    pac.next_dir = DIR_UP;    break;
        case GLUT_KEY_DOWN:  pac.next_dir = DIR_DOWN;  break;
        case GLUT_KEY_LEFT:  pac.next_dir = DIR_LEFT;  break;
        case GLUT_KEY_RIGHT: pac.next_dir = DIR_RIGHT; break;
    }
}

static void on_reshape(int w, int h) {
    glViewport(0, 0, w, h);
    glMatrixMode(GL_PROJECTION);
    glLoadIdentity();
    gluOrtho2D(0, W, H, 0);          /* верхний-левый = (0,0) */
    glMatrixMode(GL_MODELVIEW);
    glLoadIdentity();
}



int main(int argc, char **argv) {
    /* включаем замеры только при запуске с параметром bench */
    if (argc == 2 && strcmp(argv[1], "--bench") == 0) {
        bench_mode = 1;
        argc = 1;
        argv[1] = NULL;
    }

    /* одинаковые случайные числа нужны для повторяемости теста */
    srand(bench_mode ? 1u : (unsigned)time(NULL));
    memcpy(map_orig, map, sizeof(map));

    glutInit(&argc, argv);
    glutInitDisplayMode(GLUT_DOUBLE | GLUT_RGBA);
    glutInitWindowSize(W, H);
    glutCreateWindow("Pac-Man (OpenGL)");

    glEnable(GL_BLEND);
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);

    init_trig_tables();
    init_game();
    init_walls();

    glutDisplayFunc(on_display);
    glutReshapeFunc(on_reshape);
    glutKeyboardFunc(on_key_down);
    glutSpecialFunc(on_special_key);
    glutTimerFunc(1000 / FPS, on_timer, 0);

    glutMainLoop();
    return 0;
}
