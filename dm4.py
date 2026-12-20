"""ДЗ 4, задачи 5–7. Запуск примеров: python dm4.py
Проверка своего вывода: python dm4.py check proof.txt
В первой строке n m, далее n дизъюнктов и m шагов
Дизъюнкт: литералы и 0
Шаг: два номера родителей, резольвента и 0
Пример для задачи 6:
4 4
1 2 0
-1 3 0
-2 3 0
-3 0
2 4 -1 0
3 4 -2 0
1 5 2 0
7 6 0
"""
import sys
from itertools import combinations
from pathlib import Path


def dpll(cnf, model):
    while cnf:
        if any(len(c) == 0 for c in cnf):
            return None
        unit = next((c[0] for c in cnf if len(c) == 1), None)
        if unit is None:
            v = abs(cnf[0][0])
            for x in (-v, v):
                ans = dpll(cnf + [[x]], model.copy())
                if ans is not None:
                    return ans
            return None
        model[abs(unit)] = int(unit > 0)
        cnf = [[x for x in c if x != -unit] for c in cnf if unit not in c]
    return model


def solve(n, cnf):
    ans = dpll(cnf, {})
    if ans is None:
        return None
    return [i if ans.get(i, 0) else -i for i in range(1, n + 1)]


def run(name, n, cnf):
    path = Path(name + ".cnf")
    lines = [f"p cnf {n} {len(cnf)}"]
    lines += [" ".join(map(str, c + [0])) for c in cnf]
    path.write_text("\n".join(lines) + "\n", encoding="ascii")
    #читаем полученный DIMACS и запускаем решатель
    head, *rows = path.read_text(encoding="ascii").splitlines()
    _, _, nv, nc = head.split()
    clauses = [list(map(int, row.split()[:-1])) for row in rows]
    assert len(clauses) == int(nc)
    ans = solve(int(nv), clauses)
    print(path, head, "UNSAT" if ans is None else "SAT")
    if ans is not None:
        assert all(set(c).intersection(ans) for c in clauses)
        print("v", *ans, 0)
    return ans


def exactly(xs, k):
    upper = [[-x for x in t] for t in combinations(xs, k + 1)]
    lower = [list(t) for t in combinations(xs, len(xs) - k + 1)]
    return upper + lower


def task5():
    #номера клеток от 1 до 16  построчно
    hints = {6: 3, 7: 1, 8: 1, 10: 1, 11: 0, 12: 0, 14: 1, 15: 0, 16: 0}
    empty = [[-i] for i in hints]
    near = {}
    for i in hints:
        r, c = divmod(i - 1, 4)
        near[i] = [4*a + b + 1 for a in range(4) for b in range(4)
                   if max(abs(a-r), abs(b-c)) == 1 and 4*a + b + 1 not in hints]

    def field(ids):
        cnf = empty.copy()
        for i in ids:
            cnf.extend(exactly(near[i], hints[i]))
        return cnf

    cnf = field(hints)
    ans = run("field", 16, cnf)
    print("Мины:", [i for i in ans if i > 0])
    for i in hints:
        assert sum(x in ans for x in near[i]) == hints[i]
    assert solve(16, cnf + [[-x for x in ans]]) is None
    hints[10] = 0
    changed = run("changed", 16, field(hints))
    assert changed is None
    for size in range(1, len(hints) + 1):
        for ids in combinations(hints, size):
            if solve(16, field(ids)) is None and all(
                    solve(16, field(set(ids) - {x})) is not None for x in ids):
                print("Минимальный конфликт:", ids)


def check(cnf, steps):
    clauses = [None] + [set(c) for c in cnf]
    valid = True
    for i, j, result in steps:
        r = set(result)
        ok = False
        if 0 < i < len(clauses) and 0 < j < len(clauses):
            a, b = clauses[i], clauses[j]
            if a is not None and b is not None:
                ok = any(-x in b and (a - {x}) | (b - {-x}) == r for x in a)
        print(len(clauses), "OK" if ok else "ERROR")
        clauses.append(r if ok else None)
        valid = valid and ok
    valid = valid and len(clauses) > 1 and clauses[-1] == set()
    print("Вывод верный" if valid else "Вывод неверный")
    return valid


def read_proof(path):
    rows = [list(map(int, line.split())) for line in
            Path(path).read_text(encoding="utf-8-sig").splitlines() if line.strip()]
    n, m = rows[0]
    if min(n, m) < 0 or len(rows) != n + m + 1:
        raise ValueError("Неверное число строк")
    for k, row in enumerate(rows[1:]):
        if row[-1] != 0 or 0 in row[:-1] or (k >= n and len(row) < 3):
            raise ValueError(f"Ошибка формата в строке {k+2}")
    return check([r[:-1] for r in rows[1:n+1]],
                 [(r[0], r[1], r[2:-1]) for r in rows[n+1:]])


def task6():
    cnf = [[1, 2], [-1, 3], [-2, 3], [-3]]
    steps = [(2, 4, [-1]), (3, 4, [-2]), (1, 5, [2]), (7, 6, [])]
    check(cnf, steps)
    check(cnf, steps[:2] + [(1, 5, [-2]), steps[3]])


def miter(fixed=False):
    #x0, ..., x3 имеют номера 1, ..., 4. сдвиги задаём проводами
    cnf = []
    last = 4

    def neg(x):
        return not x if type(x) is bool else -x

    def add(*xs):
        c = []
        for x in xs:
            if x is True or (x is not False and -x in c):
                return
            if x is not False and x not in c:
                c.append(x)
        cnf.append(c)

    def gate(op, a, b):
        nonlocal last
        last += 1
        z = last
        if op == "xor":
            add(a, b, -z)
            add(neg(a), neg(b), -z)
            add(a, neg(b), z)
            add(neg(a), b, z)
        elif op == "or":
            add(neg(a), z)
            add(neg(b), z)
            add(a, b, -z)
        elif op == "and":
            add(a, -z)
            add(b, -z)
            add(neg(a), neg(b), z)
        return z

    x = [1, 2, 3, 4]
    y = [1, 2, 3, False]
    rhs = [gate("and", a, i < 3) for i, a in enumerate(x)] if fixed else x
    d = [gate("xor", a, b) for a, b in zip(y, rhs)]
    u = gate("or", d[0], d[1])
    v = gate("or", d[2], d[3])
    add(gate("or", u, v))
    return last, cnf


def task7():
    ans = run("miter", *miter())
    print("x =", "".join(str(int(i in ans)) for i in range(4, 0, -1)))
    run("fixed", *miter(True))


if __name__ == "__main__":
    if len(sys.argv) == 1:
        task5()
        task6()
        task7()
    elif len(sys.argv) == 3 and sys.argv[1] == "check":
        sys.exit(0 if read_proof(sys.argv[2]) else 1)
    else:
        sys.exit("python dm4.py [check proof.txt]")
