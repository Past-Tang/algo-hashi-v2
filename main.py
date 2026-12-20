# v2: Zero-stdlib-py-import bitmask range-narrowing & connectivity Hashiwokakero solver.
import gc

gc.disable()
try:
    from posix import (
        environ as _env,
        listdir as _listdir,
        open as _open,
        read as _read,
        write as _write,
        close as _close,
        _exit,
        O_RDONLY as _ORD,
        O_WRONLY as _OWR,
        O_CREAT as _OCR,
        O_TRUNC as _OTR,
    )
    _OB = 0
except ImportError:
    from nt import (
        environ as _env,
        listdir as _listdir,
        open as _open,
        read as _read,
        write as _write,
        close as _close,
        _exit,
        O_RDONLY as _ORD,
        O_WRONLY as _OWR,
        O_CREAT as _OCR,
        O_TRUNC as _OTR,
        O_BINARY as _OB,
    )


def solve_hashi(raw):
    lines = raw.splitlines()
    hdr = lines[0].split()
    rows = int(hdr[0])
    cols = int(hdr[1])
    grid = [bytearray(lines[r + 1][:cols]) for r in range(rows)]

    island_at = [[-1] * cols for _ in range(rows)]
    req = []
    coords = []
    for r in range(rows):
        row = grid[r]
        for c in range(cols):
            ch = row[c]
            if 49 <= ch <= 56:  # '1'..'8'
                idx = len(req)
                island_at[r][c] = idx
                req.append(ch - 48)
                coords.append((r, c))

    n_isl = len(req)
    if n_isl <= 1:
        return b"\n".join(bytes(r) for r in grid) + b"\n"

    edges = []  # (u, v, is_horiz, r1, c1, r2, c2)
    inc = [[] for _ in range(n_isl)]

    horiz_at = [[-1] * cols for _ in range(rows)]
    cross = []

    # Horizontal visible pairs
    for r in range(rows):
        prev_u = -1
        prev_c = -1
        iat_r = island_at[r]
        hat_r = horiz_at[r]
        for c in range(cols):
            u = iat_r[c]
            if u >= 0:
                if prev_u >= 0 and c > prev_c + 1:
                    eid = len(edges)
                    edges.append((prev_u, u, True, r, prev_c, r, c))
                    cross.append([])
                    inc[prev_u].append((eid, u))
                    inc[u].append((eid, prev_u))
                    for cc in range(prev_c + 1, c):
                        hat_r[cc] = eid
                prev_u = u
                prev_c = c

    # Vertical visible pairs + O(R*C) direct crossing table
    for c in range(cols):
        prev_u = -1
        prev_r = -1
        for r in range(rows):
            u = island_at[r][c]
            if u >= 0:
                if prev_u >= 0 and r > prev_r + 1:
                    eid = len(edges)
                    edges.append((prev_u, u, False, prev_r, c, r, c))
                    c_list = []
                    for rr in range(prev_r + 1, r):
                        he = horiz_at[rr][c]
                        if he >= 0:
                            c_list.append(he)
                            cross[he].append(eid)
                    cross.append(c_list)
                    inc[prev_u].append((eid, u))
                    inc[u].append((eid, prev_u))
                prev_u = u
                prev_r = r

    n_edges = len(edges)

    lo = [0] * n_edges
    hi = [2] * n_edges
    for eid, (u, v, _, _, _, _, _) in enumerate(edges):
        ru = req[u]
        rv = req[v]
        cap = 2
        if ru < cap:
            cap = ru
        if rv < cap:
            cap = rv
        if n_isl > 2:
            if ru == 1 and rv == 1:
                cap = 0
            elif ru == 2 and rv == 2 and cap > 1:
                cap = 1
        hi[eid] = cap

    all_isl_mask = (1 << n_isl) - 1
    bit_of = [1 << u for u in range(n_isl)]
    edge_u = [e[0] for e in edges]
    edge_v = [e[1] for e in edges]
    edge_dirty = [bit_of[e[0]] | bit_of[e[1]] for e in edges]
    inc_eids = [tuple([eid for eid, _ in inc[u]]) for u in range(n_isl)]
    inc_pairs = [tuple([(eid, bit_of[nb]) for eid, nb in inc[u]]) for u in range(n_isl)]
    cross_t = [tuple(c) for c in cross]

    def propagate(lo_arr, hi_arr, dirty_mask, check_conn=False, check_sat=False):
        while dirty_mask:
            lsb = dirty_mask & -dirty_mask
            dirty_mask ^= lsb
            u = lsb.bit_length() - 1
            s_lo = 0
            s_hi = 0
            for eid in inc_eids[u]:
                s_lo += lo_arr[eid]
                s_hi += hi_arr[eid]
            ru = req[u]
            if s_lo > ru or s_hi < ru:
                return False
            slack = s_hi - ru
            rem = ru - s_lo
            u_bit = bit_of[u]
            for eid, nb_bit in inc_pairs[u]:
                l_val = lo_arr[eid]
                h_val = hi_arr[eid]
                if l_val == h_val:
                    continue
                nl = h_val - slack
                nh = l_val + rem
                if nl > l_val:
                    if nl > h_val:
                        return False
                    was_zero = l_val == 0
                    lo_arr[eid] = nl
                    l_val = nl
                    check_sat = True
                    dirty_mask |= u_bit | nb_bit
                    if was_zero:
                        for ce in cross_t[eid]:
                            if lo_arr[ce] > 0:
                                return False
                            if hi_arr[ce] > 0:
                                hi_arr[ce] = 0
                                check_conn = True
                                dirty_mask |= edge_dirty[ce]
                if nh < h_val:
                    if nh < l_val:
                        return False
                    hi_arr[eid] = nh
                    if nh == 0:
                        check_conn = True
                    dirty_mask |= u_bit | nb_bit

        if check_conn:
            poss_adj = [0] * n_isl
            for u in range(n_isl):
                m = 0
                for eid, nb_bit in inc_pairs[u]:
                    if hi_arr[eid]:
                        m |= nb_bit
                poss_adj[u] = m
            vis = 1
            front = 1
            while front and vis != all_isl_mask:
                b = front & -front
                front ^= b
                nxt = poss_adj[b.bit_length() - 1] & ~vis
                vis |= nxt
                front |= nxt
            if vis != all_isl_mask:
                return False

        if check_sat:
            comm_adj = [0] * n_isl
            open_isl = 0
            for u in range(n_isl):
                s_lo = 0
                m = 0
                for eid, nb_bit in inc_pairs[u]:
                    lv = lo_arr[eid]
                    if lv:
                        m |= nb_bit
                        s_lo += lv
                comm_adj[u] = m
                if s_lo < req[u]:
                    open_isl |= bit_of[u]
            unseen = all_isl_mask ^ open_isl
            while unseen:
                seed = unseen & -unseen
                comp = seed
                front = seed
                saturated = True
                while front:
                    b = front & -front
                    front ^= b
                    if open_isl & b:
                        saturated = False
                    nxt = comm_adj[b.bit_length() - 1] & ~comp
                    comp |= nxt
                    front |= nxt
                if saturated and comp != all_isl_mask:
                    return False
                unseen &= ~comp

        return True

    if not propagate(lo, hi, all_isl_mask, True, True):
        return b""

    def search(lo_arr, hi_arr):
        best_eid = -1
        best_score = 999999
        for u in range(n_isl):
            open_cnt = 0
            s_lo = 0
            s_hi = 0
            first_e = -1
            narrow_e = -1
            for eid in inc_eids[u]:
                lv = lo_arr[eid]
                hv = hi_arr[eid]
                s_lo += lv
                s_hi += hv
                diff = hv - lv
                if diff > 0:
                    open_cnt += 1
                    if first_e < 0:
                        first_e = eid
                    if diff == 1 and narrow_e < 0:
                        narrow_e = eid
            if open_cnt > 0:
                ru = req[u]
                tight = s_hi - ru
                rem = ru - s_lo
                if rem < tight:
                    tight = rem
                pick_e = narrow_e if narrow_e >= 0 else first_e
                diff = hi_arr[pick_e] - lo_arr[pick_e]
                score = tight * 16 + open_cnt * 4 + diff
                if score < best_score:
                    best_score = score
                    best_eid = pick_e
                    if score <= 25:
                        break

        if best_eid < 0:
            return lo_arr

        dirty_pair = edge_dirty[best_eid]
        e_cross = cross_t[best_eid]
        v_hi = hi_arr[best_eid]
        v_lo = lo_arr[best_eid]
        for val in range(v_hi, v_lo - 1, -1):
            if val == v_lo:
                n_lo = lo_arr
                n_hi = hi_arr
            else:
                n_lo = lo_arr[:]
                n_hi = hi_arr[:]
            was_zero = n_lo[best_eid] == 0
            n_lo[best_eid] = val
            n_hi[best_eid] = val
            d_mask = dirty_pair
            c_conn = val == 0
            c_sat = val > 0
            ok = True
            if val > 0 and was_zero:
                for ce in e_cross:
                    if n_lo[ce] > 0:
                        ok = False
                        break
                    if n_hi[ce] > 0:
                        n_hi[ce] = 0
                        c_conn = True
                        d_mask |= edge_dirty[ce]
            if ok and propagate(n_lo, n_hi, d_mask, c_conn, c_sat):
                res = search(n_lo, n_hi)
                if res is not None:
                    return res
        return None

    sol = search(lo, hi)
    if sol is not None:
        for eid, val in enumerate(sol):
            if val <= 0:
                continue
            _, _, is_h, r1, c1, r2, c2 = edges[eid]
            if is_h:
                ch = 61 if val == 2 else 45  # '=' or '-'
                row = grid[r1]
                for c in range(c1 + 1, c2):
                    row[c] = ch
            else:
                ch = 35 if val == 2 else 124  # '#' or '|'
                for r in range(r1 + 1, r2):
                    grid[r][c1] = ch

    return b"\n".join(bytes(r) for r in grid) + b"\n"


def main():
    eg = _env.get
    in_dir = eg("MAKEFUN_INPUT_DIR") or eg(b"MAKEFUN_INPUT_DIR") or "/input"
    out_dir = eg("MAKEFUN_OUTPUT_DIR") or eg(b"MAKEFUN_OUTPUT_DIR") or "/output"
    if isinstance(in_dir, bytes):
        in_dir = in_dir.decode()
    if isinstance(out_dir, bytes):
        out_dir = out_dir.decode()

    fname = _listdir(in_dir)[0]
    fd = _open(in_dir + "/" + fname, _ORD | _OB)
    raw = _read(fd, 4096)
    _close(fd)

    out_bytes = solve_hashi(raw)
    stem = fname[:-3] if fname.endswith(".in") else fname
    ofd = _open(
        out_dir + "/" + stem + ".out",
        _OWR | _OCR | _OTR | _OB,
        0o644,
    )
    _write(ofd, out_bytes)
    _close(ofd)
    _exit(0)


if __name__ == "__main__":
    main()
