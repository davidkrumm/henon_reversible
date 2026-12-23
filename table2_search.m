// Returns the cycles of H_{1,t}(x,y) = (y, -x + y^2 + t), where t = A/B^2
// in lowest terms, as lists [a_0, ..., a_{n-1}] of first coordinates.
// The input roots is the list of residues r mod B with r^2 = -A (mod B).
//
// Method: write the coordinates of a periodic point as a_i = c_i/B with c_i
// in Z. The recurrence a_{i+2} = -a_i + a_{i+1}^2 + t then becomes
//     c_{i+2} = (c_{i+1}^2 + A)/B - c_i,
// so every c_i satisfies c_i^2 = -A (mod B). Periodic points lie in the box
// |a_i| <= 1 + sqrt(1 + |t|), i.e. |c_i| <= M. Starting from each candidate
// point in the box, follow its forward orbit until it either leaves the
// candidate set (not periodic) or returns to a point already on the current
// path (a cycle).
Cycles := function(A, B, roots)
    M := B + Isqrt(B^2 + Abs(A));
    L := &cat[ [-M + ((r + M) mod B) .. M by B] : r in roots ];
    seen := AssociativeArray();
    cycles := [];
    for c0 in L, c1 in L do
        P := <c0, c1>;
        if IsDefined(seen, P) then continue; end if;
        path := [];
        while not IsDefined(seen, P) do
            seen[P] := true;
            Append(~path, P);
            c2 := (P[2]^2 + A) div B - P[1];
            if Abs(c2) gt M or (c2^2 + A) mod B ne 0 then
                path := [];                     // not periodic
                break;
            end if;
            P := <P[2], c2>;
        end while;
        i := Index(path, P);
        if i gt 0 then
            Append(~cycles, [Q[1]/B : Q in path[i..#path]]);
        end if;
    end for;
    return cycles;
end function;

Bmax  := 200;
tmin  := -20;

// Search all t = A/B^2 in lowest terms with 1 <= B <= Bmax and tmin <= t <= 1.
// For each cycle length n, record and print the first example found.
found := AssociativeArray();                    // n -> <t, [a_0, ..., a_{n-1}]>
for B in [1..Bmax] do
    sqrts := [[r : r in [0..B-1] | (r^2 - s) mod B eq 0] : s in [0..B-1]];
    for A in [tmin*B^2 .. B^2] do
        if Gcd(A, B) ne 1 then continue; end if;
        roots := sqrts[((-A) mod B) + 1];
        if #roots eq 0 then continue; end if;
        for cyc in Cycles(A, B, roots) do
            n := #cyc;
            if not IsDefined(found, n) then
                found[n] := <A/B^2, cyc>;
                printf "n = %o: t = %o, a_i = %o\n", n, A/B^2, cyc;
            end if;
        end for;
    end for;
end for;