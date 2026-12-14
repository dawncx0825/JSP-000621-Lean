# Statement and reuse map

|Original item|Formal item|Scope|
|---|---|---|
|[Erdős 757](https://www.erdosproblems.com/757), [JSP-000621](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0601-0700.md#JSP-000621)|Erdos757.Target|The catalog asks for a fixed positive proportion. The original asks for the best constant. Only the latter would complete this project.|
|Formal Conjectures [IsSidon](https://github.com/google-deepmind/formal-conjectures/blob/6a74b2ec93ffb200a8b7d6182b88064d1170dcd3/FormalConjecturesForMathlib/Combinatorics/Basic.lean)|OPL/Erdos757/Statement.lean, root IsSidon|Same commutative monoid, memberships and disjunction. No disequalities required of the summands.|
|[IsAdmissible](https://github.com/google-deepmind/formal-conjectures/blob/6a74b2ec93ffb200a8b7d6182b88064d1170dcd3/FormalConjectures/ErdosProblems/757.lean)|Erdos757.IsAdmissible|Same real set, finiteness, every B⊆A with B.ncard=4, 11≤(B−B).ncard, subset S, real coercions. Each positive distance contributes ±d, plus 0. definitions_agree is rfl against the B predicate.|
|erdos_757.answer|JSP621/Definitions.lean|Replaced the open placeholder by 5/9 in ℝ. The exact target is a proposition, with no proof declaration named erdos_757.|
|A upper|OpenProblemsLab.E757.FiveNinths.sSup_le_five_ninths|Direct import of Statement and FiveNinths. Avoid the separate Solution and Challenge module names shared by A and B.|
|B geometry|Erdos757EightFifteenths.apEdges_inA, apEdges_sparse, weakSidon, ap3|F in paper labels h,0,…,5 is B’s F7 with labels 0,1,…,6. Q uses 6 and 7 as centers locally.|
|B reduction|PA757.sidon_complement and sidon_complement_bound|Gives both directions of cover_iff, no assumption about the answer.|
|B counting|PA757.sparse_inequality, six_elevenths_le_sSup|I11 for arbitrary sparse InA systems on an infinite ambient type. Applies to ℝ. Does not imply 5/9 for all n.|
|B matching|PA757.hall_capacity, hall_capacity_slots|Capacitated Hall used to prove the strict inequality and reserve in arbitrary critical systems.|
|B types|PA757.System, E757.verts, tau, del, ncomp, PA757.Connected, CutFree|Used directly. verts omits isolated vertices. New reductions count these separately when needed.|
|Final equality|JSP621.target_iff, target_of_unscored|Equivalence and sufficient condition, respectively. The final unconditional equality is open.|
