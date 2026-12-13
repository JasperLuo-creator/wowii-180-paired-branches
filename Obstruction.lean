/-
A 17-vertex obstruction to the maximum-independent-set strengthening of
Written on the Wall II, problem 180.  Lean 4.36.0, standard library only.
No claim about a counterexample to the original inequality is made here.
-/
import Std

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

set_option synthInstance.maxSize 4096

namespace PairedBranches

abbrev V := Fin 17
abbrev Mark := V → Bool

def edges : List (V × V) :=
  [(0,1), (1,2), (1,5), (2,3), (2,5), (3,4), (3,7), (3,12), (5,6),
   (6,8), (6,13), (7,8), (8,9), (9,10), (9,11), (12,13), (13,14),
   (14,15), (14,16)]

def Adj (u v : V) : Prop := (u,v) ∈ edges ∨ (v,u) ∈ edges
instance (u v : V) : Decidable (Adj u v) := by unfold Adj; infer_instance

theorem symm {u v : V} (a : Adj u v) : Adj v u := Or.symm a
theorem loopless : ∀ v : V, ¬ Adj v v := by decide +kernel

def mark (xs : List V) : Mark := fun i => decide (i ∈ xs)
def w (s : Mark) (i : V) : Nat := (s i).toNat
def card (s : Mark) : Nat := (List.ofFn (w s)).sum

theorem cap (s : Mark) (i : V) : w s i ≤ 1 := Bool.toNat_le _

theorem card_expansion (s : Mark) : card s =
    w s 0 + w s 1 + w s 2 + w s 3 + w s 4 + w s 5 + w s 6 + w s 7 +
    w s 8 + w s 9 + w s 10 + w s 11 + w s 12 + w s 13 + w s 14 + w s 15 + w s 16 := by
  change ([w s 0, w s 1, w s 2, w s 3, w s 4, w s 5, w s 6, w s 7, w s 8,
           w s 9, w s 10, w s 11, w s 12, w s 13, w s 14, w s 15, w s 16] : List Nat).sum = _
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

-- Distances are certified by an edge-wise bound and a decreasing parent map.
inductive Walk : V → Nat → Prop where
  | start : Walk 0 0
  | step {u v : V} {n : Nat} : Walk u n → Adj u v → Walk v (n+1)

def Shortest (dist : V → Nat) : Prop :=
  ∀ v, Walk v (dist v) ∧ ∀ k, Walk v k → dist v ≤ k

def level (v : V) : Nat := [0,1,2,3,4,2,3,4,4,5,6,6,4,4,5,6,6].getD v.val 0
def parent (v : V) : V := ([0,0,1,2,3,1,5,3,6,8,9,9,3,6,13,14,14] : List V).getD v.val 0

theorem predecessor : ∀ v : V, v ≠ 0 →
    Adj (parent v) v ∧ level v = level (parent v) + 1 := by decide +kernel
theorem lipschitz : ∀ u v : V, Adj u v → level v ≤ level u + 1 := by decide +kernel

theorem hasWalk (v : V) : Walk v (level v) := by
  by_cases hv : v = 0
  · subst v
    exact Walk.start
  · have hp := predecessor v hv
    rw [hp.2]
    exact Walk.step (hasWalk (parent v)) hp.1
termination_by level v
decreasing_by omega

theorem distances : Shortest level := by
  intro v
  refine ⟨hasWalk v, ?_⟩
  intro n path
  induction path with
  | start => exact Nat.le_refl 0
  | step _ he ih => exact Nat.le_trans (lipschitz _ _ he) (Nat.succ_le_succ ih)

def evenCount (dist : V → Nat) := card (fun i => decide (dist i % 2 = 0))
theorem even_twelve : evenCount level = 12 := by decide +kernel

def Independent (s : Mark) : Prop := ∀ u v : V, Adj u v → w s u + w s v ≤ 1
def Maximum (s : Mark) : Prop := Independent s ∧ ∀ t, Independent t → card t ≤ card s
def DisjointSets (s t : Mark) : Prop := ∀ i, w s i + w t i ≤ 1

def witness : Mark := mark [0,2,4,6,7,10,11,12,15,16]
theorem witness_spec : Independent witness ∧ card witness = 10 := by
  unfold Independent
  decide +kernel

theorem witness_maximum : Maximum witness := by
  refine ⟨witness_spec.1, ?_⟩
  intro s h
  have p := h 0 1 (by decide)
  have q := h 2 5 (by decide)
  have r := h 3 4 (by decide)
  have a := h 7 8 (by decide)
  have b := h 9 10 (by decide)
  have c := h 12 13 (by decide)
  have d := h 14 15 (by decide)
  have f := cap s 6
  have g := cap s 11
  have j := cap s 16
  rw [witness_spec.2, card_expansion]
  omega

theorem residual_attained : ∃ t, Independent t ∧ DisjointSets witness t ∧ card t = 4 := by
  refine ⟨mark [1,3,9,14], ?_⟩
  unfold Independent DisjointSets
  decide +kernel

-- The ten forced vertices exclude every possible large residual set.
theorem forced (s : Mark) (h : Maximum s) :
    w s 0 = 1 ∧ w s 2 = 1 ∧ w s 4 = 1 ∧ w s 6 = 1 ∧ w s 7 = 1 ∧
    w s 10 = 1 ∧ w s 11 = 1 ∧ w s 12 = 1 ∧ w s 15 = 1 ∧ w s 16 = 1 := by
  have lower := h.2 witness witness_spec.1
  rw [witness_spec.2, card_expansion] at lower
  have e0_1 := h.1 0 1 (by decide)
  have e1_2 := h.1 1 2 (by decide)
  have e1_5 := h.1 1 5 (by decide)
  have e2_3 := h.1 2 3 (by decide)
  have e2_5 := h.1 2 5 (by decide)
  have e3_4 := h.1 3 4 (by decide)
  have e3_7 := h.1 3 7 (by decide)
  have e3_12 := h.1 3 12 (by decide)
  have e5_6 := h.1 5 6 (by decide)
  have e6_8 := h.1 6 8 (by decide)
  have e6_13 := h.1 6 13 (by decide)
  have e7_8 := h.1 7 8 (by decide)
  have e8_9 := h.1 8 9 (by decide)
  have e9_10 := h.1 9 10 (by decide)
  have e9_11 := h.1 9 11 (by decide)
  have e12_13 := h.1 12 13 (by decide)
  have e13_14 := h.1 13 14 (by decide)
  have e14_15 := h.1 14 15 (by decide)
  have e14_16 := h.1 14 16 (by decide)
  have u0 := cap s 0
  have u2 := cap s 2
  have u4 := cap s 4
  have u6 := cap s 6
  have u7 := cap s 7
  have u10 := cap s 10
  have u11 := cap s 11
  have u12 := cap s 12
  have u15 := cap s 15
  have u16 := cap s 16
  omega

theorem residual_bound (s t : Mark) (hs : Maximum s) (ht : Independent t)
    (hd : DisjointSets s t) : card t ≤ 4 := by
  obtain ⟨h0,h2,h4,h6,h7,h10,h11,h12,h15,h16⟩ := forced s hs
  have d0 := hd 0
  have d2 := hd 2
  have d4 := hd 4
  have d6 := hd 6
  have d7 := hd 7
  have d10 := hd 10
  have d11 := hd 11
  have d12 := hd 12
  have d15 := hd 15
  have d16 := hd 16
  have h15' := ht 1 5 (by decide)
  have h89 := ht 8 9 (by decide)
  have h1314 := ht 13 14 (by decide)
  have h3 := cap t 3
  rw [card_expansion]
  omega

-- A nonempty induced subgraph is connected if every nontrivial cut has an edge.
def ConnectedOn (s : Mark) : Prop :=
  (∃ x, w s x = 1) ∧ ∀ side : Mark,
    (∃ x, w s x = 1 ∧ side x = true) →
    (∃ y, w s y = 1 ∧ side y = false) →
    ∃ u v, w s u = 1 ∧ w s v = 1 ∧ side u = true ∧ side v = false ∧ Adj u v

def Dominates (s : Mark) : Prop :=
  ∀ x, ∃ u, w s u = 1 ∧ (u = x ∨ Adj x u)

def CDS (s : Mark) : Prop := ConnectedOn s ∧ Dominates s

-- Deleting B separates x from y.  Every connected dominating set meets B.
theorem hits (s : Mark) (hs : CDS s) (L B : List V) (x y : V)
    (cert : x ∈ L ∧ y ∉ L ∧ y ∉ B ∧
      ∀ u v : V, u ∈ L → v ∉ L → Adj u v → v ∈ B) :
    ∃ u ∈ B, w s u = 1 := by
  obtain ⟨xl,yl,yb,cut⟩ := cert
  apply Classical.byContradiction
  intro miss
  obtain ⟨i,hi,hix⟩ := hs.2 x
  obtain ⟨j,hj,hjy⟩ := hs.2 y
  have il : i ∈ L := by
    rcases hix with rfl | h
    · exact xl
    · by_cases p : i ∈ L
      · exact p
      · exact False.elim (miss ⟨i,cut x i xl p h,hi⟩)
  have jl : j ∉ L := by
    rcases hjy with rfl | h
    · exact yl
    · exact fun h' => yb (cut j y h' yl (symm h))
  obtain ⟨u,v,_,hv,ul,vl,uv⟩ := hs.1.2 (mark L)
    ⟨i,hi,by simp [mark,il]⟩ ⟨j,hj,by simp [mark,jl]⟩
  simp only [mark, decide_eq_true_eq, decide_eq_false_iff_not] at ul vl
  exact miss ⟨v,cut u v ul vl uv,hv⟩

theorem cds_bound (s : Mark) (hs : CDS s) : 9 ≤ card s := by
  have k0 := hits s hs [0] [1] 0 4 (by decide +kernel)
  have k1 := hits s hs [4] [3] 4 0 (by decide +kernel)
  have k2 := hits s hs [9,10,11] [8] 9 0 (by decide +kernel)
  have k3 := hits s hs [10] [9] 10 0 (by decide +kernel)
  have k4 := hits s hs [14,15,16] [13] 14 0 (by decide +kernel)
  have k5 := hits s hs [15] [14] 15 0 (by decide +kernel)
  have k6 := hits s hs [0,1] [2,5] 0 4 (by decide +kernel)
  have k7 := hits s hs [0,1,5] [2,6] 0 4 (by decide +kernel)
  have k8 := hits s hs [8,9,10,11] [6,7] 8 0 (by decide +kernel)
  have k9 := hits s hs [13,14,15,16] [6,12] 13 0 (by decide +kernel)
  have k10 := hits s hs [3,4] [2,7,12] 3 0 (by decide +kernel)
  have k11 := hits s hs [0,1,2,3,4] [5,7,12] 0 6 (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, or_and_right,
    exists_or] at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11
  rw [card_expansion]
  omega

-- The strengthened claim at a root requires a maximum independent set s, a
-- disjoint independent set t and a connected dominating set D such that
-- |D| ≤ |V| - evenCount + |t| - 1.  The rearrangement avoids natural subtraction.
def Feasible (dist : V → Nat) : Prop :=
  ∃ s t D : Mark, Maximum s ∧ Independent t ∧ DisjointSets s t ∧ CDS D ∧
    card D + evenCount dist + 1 ≤ 17 + card t

theorem not_feasible (dist : V → Nat) (h : Shortest dist) : ¬ Feasible dist := by
  have eq : dist = level := by
    funext v
    exact Nat.le_antisymm ((h v).2 _ (hasWalk v)) ((distances v).2 _ (h v).1)
  subst dist
  rintro ⟨s,t,D,hs,ht,hd,hD,hsize⟩
  have a := residual_bound s t hs ht hd
  have b := cds_bound D hD
  rw [even_twelve] at hsize
  omega

/-- A simple undirected graph reached from 0, with a shortest-distance map.
No valid distance map allows the stronger bound, even at this one root. -/
theorem counterexample :
    (∀ u v : V, Adj u v ↔ Adj v u) ∧ (∀ u, ¬ Adj u u) ∧
    (∀ v, ∃ k, Walk v k) ∧ (∃ dist, Shortest dist) ∧
    Maximum witness ∧ (∀ dist, Shortest dist → ¬ Feasible dist) :=
  ⟨fun _ _ => ⟨symm,symm⟩, loopless, fun v => ⟨level v, hasWalk v⟩,
    ⟨level,distances⟩, witness_maximum, not_feasible⟩

#print axioms counterexample

-- Each later copy shares only its vertex 0 with the previous graph.
-- The remaining 16 vertices form a tile. No shared vertex is counted twice.
def tile (s : Mark) := card s - w s 0

theorem tile_max (s : Mark) (hs : Independent s) : tile s ≤ 9 := by
  have h12 := hs 1 2 (by decide)
  have h15 := hs 1 5 (by decide)
  have h25 := hs 2 5 (by decide)
  have tri : w s 1 + w s 2 + w s 5 ≤ 1 := by omega
  have p := hs 3 4 (by decide)
  have q := cap s 6
  have a := hs 7 8 (by decide)
  have b := hs 9 10 (by decide)
  have c := cap s 11
  have d := hs 12 13 (by decide)
  have e := hs 14 15 (by decide)
  have f := cap s 16
  unfold tile
  rw [card_expansion]
  omega

theorem tile_sum (s t : Mark) (hs : Independent s) (ht : Independent t)
    (hd : DisjointSets s t) : tile s + tile t ≤ 15 := by
  have s12 := hs 1 2 (by decide)
  have s15 := hs 1 5 (by decide)
  have s25 := hs 2 5 (by decide)
  have tri_s : w s 1 + w s 2 + w s 5 ≤ 1 := by omega
  have t12 := ht 1 2 (by decide)
  have t15 := ht 1 5 (by decide)
  have t25 := ht 2 5 (by decide)
  have tri_t : w t 1 + w t 2 + w t 5 ≤ 1 := by omega
  have d3 := hd 3
  have d4 := hd 4
  have d6 := hd 6
  have d7 := hd 7
  have d8 := hd 8
  have d9 := hd 9
  have d10 := hd 10
  have d11 := hd 11
  have d12 := hd 12
  have d13 := hd 13
  have d14 := hd 14
  have d15 := hd 15
  have d16 := hd 16
  unfold tile
  rw [card_expansion, card_expansion]
  omega

theorem tile_residual (s t : Mark) (hs : Independent s) (ht : Independent t)
    (hd : DisjointSets s t) (full : tile s = 9) : tile t ≤ 4 := by
  have s1_2 := hs 1 2 (by decide)
  have s1_5 := hs 1 5 (by decide)
  have s2_5 := hs 2 5 (by decide)
  have s3_4 := hs 3 4 (by decide)
  have s3_7 := hs 3 7 (by decide)
  have s5_6 := hs 5 6 (by decide)
  have s6_8 := hs 6 8 (by decide)
  have s6_13 := hs 6 13 (by decide)
  have s7_8 := hs 7 8 (by decide)
  have s9_10 := hs 9 10 (by decide)
  have s9_11 := hs 9 11 (by decide)
  have s12_13 := hs 12 13 (by decide)
  have s14_15 := hs 14 15 (by decide)
  have s14_16 := hs 14 16 (by decide)
  have tri : w s 1 + w s 2 + w s 5 ≤ 1 := by omega
  have u4 := cap s 4
  have u6 := cap s 6
  have u7 := cap s 7
  have u10 := cap s 10
  have u11 := cap s 11
  have u12 := cap s 12
  have u15 := cap s 15
  have u16 := cap s 16
  unfold tile at full
  rw [card_expansion] at full
  have leaves : w s 10 + w s 11 + w s 15 + w s 16 = 4 := by omega
  have rest : w s 4 + w s 6 + w s 7 + w s 12 = 4 := by omega
  have d4 := hd 4
  have d6 := hd 6
  have d7 := hd 7
  have d10 := hd 10
  have d11 := hd 11
  have d12 := hd 12
  have d15 := hd 15
  have d16 := hd 16
  have t12 := ht 1 2 (by decide)
  have t15 := ht 1 5 (by decide)
  have t25 := ht 2 5 (by decide)
  have t3 := cap t 3
  have t89 := ht 8 9 (by decide)
  have t1314 := ht 13 14 (by decide)
  unfold tile
  rw [card_expansion]
  omega

/-- Linear inequality controlling the cost of imbalance between colour classes. -/
theorem tile_weight (s t : Mark) (hs : Independent s) (ht : Independent t)
    (hd : DisjointSets s t) : 3 * tile s + tile t ≤ 31 := by
  have top := tile_max s hs
  by_cases h : tile s = 9
  · have r := tile_residual s t hs ht hd h
    omega
  · have b := tile_sum s t hs ht hd
    omega

theorem joint_attainment :
    (∃ s t, Independent s ∧ Independent t ∧ DisjointSets s t ∧
      w s 0 = 1 ∧ w s 10 = 1 ∧ w s 11 = 1 ∧ w s 15 = 1 ∧ w s 16 = 1 ∧
      tile s = 9 ∧ tile t = 4) ∧
    (∃ s t, Independent s ∧ Independent t ∧ DisjointSets s t ∧
      w s 0 = 1 ∧ w s 10 = 1 ∧ w s 11 = 1 ∧ w s 15 = 1 ∧ w s 16 = 1 ∧
      tile s = 8 ∧ tile t = 7) := by
  constructor
  · refine ⟨witness, mark [1,3,9,14], ?_⟩
    unfold Independent DisjointSets
    decide +kernel
  · refine ⟨mark [0,3,5,8,10,11,13,15,16], mark [1,4,6,7,9,12,14], ?_⟩
    unfold Independent DisjointSets
    decide +kernel

#print axioms tile_weight
#print axioms joint_attainment

end PairedBranches
