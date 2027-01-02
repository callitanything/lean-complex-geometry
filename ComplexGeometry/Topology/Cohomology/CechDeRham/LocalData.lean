module

public import ComplexGeometry.Manifold.OneForm.Cohomology.RealDeRhamClass
import ComplexGeometry.Topology.Cohomology.CechDeRham.Periods
import ComplexGeometry.Topology.Cohomology.CechDeRham.TotalPrimitive
public import TauCeti.Geometry.Manifold.Metrizable
public import ANNS.ChapterII.SingularEdgeCover
public import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPeriods
public import ComplexGeometry.Topology.Cohomology.CechDeRham.SmoothCocycle

/-!
# Closed two-forms and Čech cocycles

Let the periods of a closed two-form be the values of the class of a Čech cocycle `c`. Then the
form has primitives on the members of the cover, the integrals of the differences of the primitives
along smooth paths are differences of values of functions on the intersections, and the coboundary
of these functions is `-c`. The cover is arbitrary.
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.Singular
open CategoryTheory Simplicial SSet TauCeti TopologicalSpace Opposite
open ANNS ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge Comparison
open ANNS.Integral.CechSimplicial
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A smooth simplex of an open subset as a smooth simplex of the manifold. -/
def extendSimplex {V : Opens M} {k : ℕ} (s : SmoothSimplex 𝓘(ℝ, E) V k) :
    SmoothSimplex 𝓘(ℝ, E) M k :=
  (smoothSingularSubcomplexMap (Subtype.val : V → M) contMDiff_subtypeVal).app _ s

/-- The inclusion of an open subset, on singular simplices. -/
def inclusionSimplex (V : Opens M) : singularSet V ⟶ singularSet M :=
  TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem coe_extendSimplex {V : Opens M} {k : ℕ} (s : SmoothSimplex 𝓘(ℝ, E) V k) :
    (extendSimplex s).val = (inclusionSimplex V).app _ s.val := by
  have h := congrArg (fun f ↦ f.app (op ⦋k⦌) s) (smoothSingularSubcomplexMap_ι
    (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (φ := (Subtype.val : V → M)) contMDiff_subtypeVal)
  exact h

/-- The vertex of a smooth path opposite to the vertex `j`: the end of the path for `j = 0` and
the start for `j = 1`. -/
def oppositeVertex {N : Type} [TopologicalSpace N] [ChartedSpace E N]
    (s : SmoothSimplex 𝓘(ℝ, E) N 1) (j : Fin 2) : N :=
  SmoothSimplex.equiv₀ 𝓘(ℝ, E) N ((smoothSingularSubcomplex 𝓘(ℝ, E) N : SSet).δ j s)

section Pieces

variable {ι : Type} {U : ι → Opens (TopCat.of M)}

/-- A smooth simplex of an open subset of an intersection of members of a cover. -/
def toPiece {p k : ℕ} (t : Fin (p + 1) → ι) {V : Opens M}
    (h : ∀ x ∈ V, x ∈ meet U t) (s : SmoothSimplex 𝓘(ℝ, E) V k) : piece U t _⦋k⦌ :=
  ⟨(inclusionSimplex V).app _ s.val, (mem_piece t _).mpr fun y ↦ h _ (s.val.down.hom y).property⟩

omit [T2Space M] [SigmaCompactSpace M] in
private theorem cochain_congr {p k : ℕ} (b : Cochain (patches U) ℝ k p) {t t' : Fin (p + 1) → ι}
    (ht : t = t') {x : piece U t _⦋k⦌} {y : piece U t' _⦋k⦌} (h : x.val = y.val) :
    b t x = b t' y := by
  subst ht
  rw [Subtype.ext h]

/-- The value of a cochain of degree zero in the simplicial direction at a point. -/
def pointValue {p : ℕ} (q : Cochain (patches U) ℝ 0 p) (t : Fin (p + 1) → ι) (x : M) : ℝ :=
  open Classical in if h : x ∈ meet U t then q t (vertex t ⟨x, h⟩) else 0

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem differential_piece {p k : ℕ} (b : Cochain (patches U) ℝ k p) (t : Fin (p + 1) → ι)
    {V : Opens M} (h : ∀ x ∈ V, x ∈ meet U t) (s : SmoothSimplex 𝓘(ℝ, E) V (k + 1)) :
    ANNS.Integral.CechSimplicial.differential (patches U) ℝ k p b t (toPiece t h s) =
      faceSum (A := (smoothSingularSubcomplex 𝓘(ℝ, E) V : SSet))
        (fun s ↦ b t (toPiece t h s)) s := by
  refine (congrFun (differential_eq_faceSum (b t)) (toPiece t h s)).trans ?_
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem apply_toPiece_zero {p : ℕ} (q : Cochain (patches U) ℝ 0 p) (t : Fin (p + 1) → ι)
    {V : Opens M} (h : ∀ x ∈ V, x ∈ meet U t) (r : SmoothSimplex 𝓘(ℝ, E) V 0) :
    q t (toPiece t h r) = pointValue q t (SmoothSimplex.equiv₀ 𝓘(ℝ, E) V r).val := by
  obtain ⟨v, rfl⟩ := (SmoothSimplex.equiv₀ 𝓘(ℝ, E) V).symm.surjective r
  rw [Equiv.apply_symm_apply, pointValue, dite_eq_left (h _ v.property)]
  refine cochain_congr q rfl ?_
  exact congrArg ((inclusionSimplex V).app (op ⦋0⦌)) (SmoothSimplex.coe_equiv₀_symm v)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem faceSum_toPiece (q : Cochain (patches U) ℝ 0 1) (t : Fin 2 → ι) {V : Opens M}
    (h : ∀ x ∈ V, x ∈ meet U t) (s : SmoothSimplex 𝓘(ℝ, E) V 1) :
    faceSum (A := (smoothSingularSubcomplex 𝓘(ℝ, E) V : SSet)) (fun s ↦ q t (toPiece t h s)) s =
      pointValue q t (oppositeVertex (N := V) s 0).val -
        pointValue q t (oppositeVertex (N := V) s 1).val := by
  have h₀ (j : Fin 2) : q t (toPiece t h ((smoothSingularSubcomplex 𝓘(ℝ, E) V : SSet).δ j s)) =
      pointValue q t (oppositeVertex (N := V) s j).val := apply_toPiece_zero q t h _
  rw [faceSum_one, h₀ 0, h₀ 1]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem faceSum_extend {k : ℕ} (w : SmoothSimplex 𝓘(ℝ, E) M k → ℝ) {V : Opens M}
    (s : SmoothSimplex 𝓘(ℝ, E) V (k + 1)) :
    faceSum (A := (smoothSingularSubcomplex 𝓘(ℝ, E) V : SSet)) (fun s ↦ w (extendSimplex s)) s =
      faceSum (A := (smoothSingularSubcomplex 𝓘(ℝ, E) M : SSet)) w (extendSimplex s) := by
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (congrArg w ?_)
  exact congrArg (fun f ↦ f s) (SimplicialObject.δ_naturality
    (smoothSingularSubcomplexMap (Subtype.val : V → M) contMDiff_subtypeVal) j)

end Pieces

section Construction

variable {ι : Type} {U : ι → Opens (TopCat.of M)}

omit [T2Space M] [SigmaCompactSpace M] in
/-- A point of `U i` is in the intersection indexed by the constant tuple `i`. -/
theorem mem_meet_const (i : ι) (x : M) (hx : x ∈ U i) : x ∈ meet U (fun _ : Fin 1 ↦ i) :=
  fun _ ↦ hx

/-- The difference of a cochain on a member of the cover and a function on all smooth paths. -/
def memberFunction (b : Cochain (patches U) ℝ 1 0) (w : SmoothSimplex 𝓘(ℝ, E) M 1 → ℝ) (i : ι)
    (s : SmoothSimplex 𝓘(ℝ, E) (U i : Opens M) 1) : ℝ :=
  b (fun _ ↦ i) (toPiece (V := U i) _ (mem_meet_const i) s) - w (extendSimplex (V := U i) s)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem integral_eq_faceSum_memberFunction (σ : closedForms 𝓘(ℝ, E) M 2)
    {z : SC (G := ℝ) (singularSet M) 2} {b : Cochain (patches U) ℝ 1 0}
    (h₁ : augmentation (patches U) ℝ 2 (restrict (union (patches U)).ι 2 z).val =
      ANNS.Integral.CechSimplicial.differential (patches U) ℝ 1 0 b)
    {w : SmoothSimplex 𝓘(ℝ, E) M 1 → ℝ} (hw : ∀ s : SmoothSimplex 𝓘(ℝ, E) M 2,
      z.val s.val = s.integral σ.val.val +
        faceSum (A := (smoothSingularSubcomplex 𝓘(ℝ, E) M : SSet)) w s)
    (i : ι) (s : SmoothSimplex 𝓘(ℝ, E) (U i : Opens M) 2) :
    s.integral (closedForms.mpullback (Subtype.val : ↥(U i) → M)
      contMDiff_subtypeVal 2 σ).val.val =
        faceSum (A := (smoothSingularSubcomplex 𝓘(ℝ, E) (U i : Opens M) : SSet))
          (memberFunction b w i) s := by
  have h₂ : faceSum (A := (smoothSingularSubcomplex 𝓘(ℝ, E) (U i : Opens M) : SSet))
      (memberFunction b w i) s =
        ANNS.Integral.CechSimplicial.differential (patches U) ℝ 1 0 b (fun _ ↦ i)
          (toPiece (V := U i) _ (mem_meet_const i) s) -
        faceSum (A := (smoothSingularSubcomplex 𝓘(ℝ, E) M : SSet)) w
          (extendSimplex (V := U i) s) := by
    refine (faceSum_sub _ _ s).trans ?_
    rw [← differential_piece b _ (mem_meet_const i) s, faceSum_extend]
  have h₄ : z.val (extendSimplex (V := U i) s).val =
      ANNS.Integral.CechSimplicial.differential (patches U) ℝ 1 0 b (fun _ ↦ i)
        (toPiece (V := U i) _ (mem_meet_const i) s) := by
    rw [← h₁, coe_extendSimplex]
    rfl
  rw [h₂, ← h₄, hw, add_sub_cancel_right, closedForms.coe_mpullback]
  rw [SmoothForm.coe_mpullback]
  exact (SmoothSimplex.integral_smoothSingularSubcomplexMap_app contMDiff_subtypeVal s
    σ.val.val).symm

/-- A function on the points of a member of the cover, extended by zero. -/
def memberValue (g : ∀ i, SmoothSimplex 𝓘(ℝ, E) (U i : Opens M) 0 → ℝ) (i : ι) (x : M) : ℝ :=
  open Classical in
  if h : x ∈ U i then g i ((SmoothSimplex.equiv₀ 𝓘(ℝ, E) (U i : Opens M)).symm ⟨x, h⟩) else 0

/-- A smooth simplex of a smaller open subset. -/
def includeSimplex {V W : Opens M} (h : V ≤ W) {k : ℕ} (s : SmoothSimplex 𝓘(ℝ, E) V k) :
    SmoothSimplex 𝓘(ℝ, E) W k :=
  (smoothSingularSubcomplexMap (Opens.inclusion h) (contMDiff_inclusion h)).app _ s

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem coe_includeSimplex {V W : Opens M} (h : V ≤ W) {k : ℕ} (s : SmoothSimplex 𝓘(ℝ, E) V k) :
    (includeSimplex h s).val = (TopCat.toSSet.map (TopCat.ofHom
      ⟨Opens.inclusion h, (contMDiff_inclusion (I := 𝓘(ℝ, E)) (n := ∞) h).continuous⟩)).app _
        s.val :=
  congrArg (fun f ↦ f.app (op ⦋k⦌) s) (smoothSingularSubcomplexMap_ι
    (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (φ := Opens.inclusion h) (contMDiff_inclusion h))

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem extend_include {V W : Opens M} (h : V ≤ W) {k : ℕ} (s : SmoothSimplex 𝓘(ℝ, E) V k) :
    extendSimplex (includeSimplex h s) = extendSimplex s := by
  refine Subtype.ext ?_
  rw [coe_extendSimplex, coe_extendSimplex, coe_includeSimplex]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem member_include (g : ∀ i, SmoothSimplex 𝓘(ℝ, E) (U i : Opens M) 0 → ℝ) (i : ι)
    {V : Opens M} (h : V ≤ U i) (r : SmoothSimplex 𝓘(ℝ, E) V 0) :
    g i (includeSimplex h r) = memberValue g i (SmoothSimplex.equiv₀ 𝓘(ℝ, E) V r).val := by
  obtain ⟨v, rfl⟩ := (SmoothSimplex.equiv₀ 𝓘(ℝ, E) V).symm.surjective r
  rw [Equiv.apply_symm_apply, memberValue, dite_eq_left (h v.property)]
  refine congrArg (g i) (Subtype.ext ?_)
  rw [coe_includeSimplex]
  refine (congrArg _ (SmoothSimplex.coe_equiv₀_symm (I := 𝓘(ℝ, E)) v)).trans ?_
  exact (SmoothSimplex.coe_equiv₀_symm (I := 𝓘(ℝ, E)) (⟨v.val, h v.property⟩ : U i)).symm

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem integral_include {V W : Opens M} (h : V ≤ W) {k : ℕ} (s : SmoothSimplex 𝓘(ℝ, E) V k)
    (β : SmoothForm 𝓘(ℝ, E) W ℝ k) : (includeSimplex h s).integral β.val =
      s.integral (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) β).val := by
  rw [SmoothForm.coe_mpullback]
  exact SmoothSimplex.integral_smoothSingularSubcomplexMap_app (contMDiff_inclusion h) s β.val

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem faceSum_include (g : ∀ i, SmoothSimplex 𝓘(ℝ, E) (U i : Opens M) 0 → ℝ) (i : ι)
    {V : Opens M} (h : V ≤ U i) (s : SmoothSimplex 𝓘(ℝ, E) V 1) :
    faceSum (A := (smoothSingularSubcomplex 𝓘(ℝ, E) (U i : Opens M) : SSet)) (g i)
      (includeSimplex h s) = memberValue g i (oppositeVertex (N := V) s 0).val -
        memberValue g i (oppositeVertex (N := V) s 1).val := by
  have h₀ (j : Fin 2) : g i ((smoothSingularSubcomplex 𝓘(ℝ, E) (U i : Opens M) : SSet).δ j
      (includeSimplex h s)) = memberValue g i (oppositeVertex (N := V) s j).val := by
    refine Eq.trans (congrArg (g i) ?_) (member_include g i h _)
    exact (congrArg (fun f ↦ f s) (SimplicialObject.δ_naturality
      (smoothSingularSubcomplexMap (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (Opens.inclusion h)
        (contMDiff_inclusion h)) j)).symm
  rw [faceSum_one, h₀ 0, h₀ 1]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem memberFunction_sub {b : Cochain (patches U) ℝ 1 0} {q : Cochain (patches U) ℝ 0 1}
    (h₂ : coboundary (patches U) ℝ 1 0 b =
      ANNS.Integral.CechSimplicial.differential (patches U) ℝ 0 1 q)
    (w : SmoothSimplex 𝓘(ℝ, E) M 1 → ℝ) (i j : ι)
    (s : SmoothSimplex 𝓘(ℝ, E) (U i ⊓ U j : Opens M) 1) :
    memberFunction b w j (includeSimplex inf_le_right s) -
      memberFunction b w i (includeSimplex inf_le_left s) =
        pointValue q ![i, j] (oppositeVertex (N := (U i ⊓ U j : Opens M)) s 0).val -
          pointValue q ![i, j] (oppositeVertex (N := (U i ⊓ U j : Opens M)) s 1).val := by
  have hm : ∀ x ∈ (U i ⊓ U j : Opens M), x ∈ meet U ![i, j] := fun x hx k ↦ by
    fin_cases k
    exacts [hx.1, hx.2]
  have h := congrFun (congrFun h₂ ![i, j]) (toPiece _ hm s)
  rw [differential_piece, faceSum_toPiece, Integral.CechSimplicial.coboundary_apply,
    Fin.sum_univ_two] at h
  have hj : b (![i, j] ∘ Fin.succAbove 0) (Integral.CechSimplicial.inclusion (patches U)
      (Fin.succAbove 0) ![i, j] |>.app _ (toPiece _ hm s)) =
        b (fun _ ↦ j) (toPiece (V := U j) _ (mem_meet_const j)
          (includeSimplex inf_le_right s)) := by
    refine cochain_congr b (funext fun k ↦ by fin_cases k; rfl) ?_
    change (inclusionSimplex _).app _ s.val = (inclusionSimplex _).app _ (includeSimplex _ s).val
    rw [coe_includeSimplex]
    rfl
  have hi : b (![i, j] ∘ Fin.succAbove 1) (Integral.CechSimplicial.inclusion (patches U)
      (Fin.succAbove 1) ![i, j] |>.app _ (toPiece _ hm s)) =
        b (fun _ ↦ i) (toPiece (V := U i) _ (mem_meet_const i) (includeSimplex inf_le_left s)) := by
    refine cochain_congr b (funext fun k ↦ by fin_cases k; rfl) ?_
    change (inclusionSimplex _).app _ s.val = (inclusionSimplex _).app _ (includeSimplex _ s).val
    rw [coe_includeSimplex]
    rfl
  rw [← h, memberFunction, memberFunction, extend_include, extend_include, ← hj, ← hi]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul]
  have hr (x y v : ℝ) : x - v - (y - v) = x + -y := by ring
  exact hr _ _ _

omit [T2Space M] [SigmaCompactSpace M] in
private theorem pointValue_coboundary {q : Cochain (patches U) ℝ 0 1} {c : A (GX (TopCat.of M) ℝ) U 2}
    (h₃ : coboundary (patches U) ℝ 0 1 q = -embed U ℝ 2 c) (t : Fin 3 → ι) (x : M)
    (hx : x ∈ meet U t) : pointValue q ![t 1, t 2] x - pointValue q ![t 0, t 2] x +
      pointValue q ![t 0, t 1] x = -(c t).val ⟨x, hx⟩ := by
  have h := congrFun (congrFun h₃ t) (vertex t ⟨x, hx⟩)
  rw [Integral.CechSimplicial.coboundary_apply, Fin.sum_univ_three] at h
  have hq (k : Fin 3) (a b : Fin 3) (hk : t ∘ Fin.succAbove k = ![t a, t b]) :
      q (t ∘ Fin.succAbove k) (Integral.CechSimplicial.inclusion (patches U) (Fin.succAbove k) t
        |>.app _ (vertex t ⟨x, hx⟩)) = pointValue q ![t a, t b] x := by
    have hm : x ∈ meet U ![t a, t b] := by
      rw [← hk]
      exact fun l ↦ hx _
    rw [pointValue, dite_eq_left hm]
    exact cochain_congr q hk rfl
  have he : (-embed U ℝ 2 c) t (vertex t ⟨x, hx⟩) = -(c t).val ⟨x, hx⟩ := by
    have hv : embed U ℝ 2 c t (vertex t ⟨x, hx⟩) = (c t).val (point t (vertex t ⟨x, hx⟩)) := rfl
    rw [point_vertex] at hv
    exact congrArg Neg.neg hv
  rw [he] at h
  rw [← hq 0 1 2 (funext fun k ↦ by fin_cases k <;> rfl),
    ← hq 1 0 2 (funext fun k ↦ by fin_cases k <;> rfl),
    ← hq 2 0 1 (funext fun k ↦ by fin_cases k <;> rfl), ← h]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_one_smul,
    neg_one_sq]
  have hr (x y v : ℝ) : x - y + v = x + -y + v := by ring
  exact hr _ _ _

end Construction

/-- **Local data of a Čech cocycle.** Let the periods of a closed form `σ` of degree two be the
values of the class of a Čech cocycle `c` of an open cover. Then `σ = dα i` on the member `U i`,
and there are functions `f i j` whose differences at the ends of smooth paths in `U i ⊓ U j` are
the integrals of `α j - α i`. Their coboundary is `-c`. The values of `f i j` outside `U i ⊓ U j`
have no meaning. By `transition_deriv` the functions are smooth on the intersections. -/
theorem exists_local_data {ι : Type} {U : ι → Opens M} (hU : iSup U = ⊤)
    (c : A (GX (TopCat.of M) ℝ) U 2) (hc : d (GX (TopCat.of M) ℝ) U 2 c = 0)
    (σ : closedForms 𝓘(ℝ, E) M 2)
    (h : ∀ u, deRhamPeriodEquiv E M 2 (realDeRhamClassOfModel 𝓘(ℝ, E) M 2 σ) u =
      evalSingular M ℝ 2 (toSingular (X := TopCat.of M) hU ℝ 2 (cl c hc)) u) :
    ∃ (α : ∀ i, SmoothForm 𝓘(ℝ, E) (U i) ℝ 1) (f : ι → ι → M → ℝ),
      (∀ i, SmoothForm.mpullback (Subtype.val : U i → M) contMDiff_subtypeVal σ.val =
        mextDerivₗ 𝓘(ℝ, E) 1 (α i)) ∧
      (∀ i j (s : SmoothSimplex 𝓘(ℝ, E) (U i ⊓ U j : Opens M) 1),
        s.integral (SmoothForm.mpullback (Opens.inclusion inf_le_right) (contMDiff_inclusion _)
          (α j) - SmoothForm.mpullback (Opens.inclusion inf_le_left) (contMDiff_inclusion _)
            (α i)).val =
              f i j (oppositeVertex (N := (U i ⊓ U j : Opens M)) s 0).val -
                f i j (oppositeVertex (N := (U i ⊓ U j : Opens M)) s 1).val) ∧
      ∀ (t : Fin 3 → ι) (x : M) (hx : x ∈ meet (X := TopCat.of M) U t),
        f (t 1) (t 2) x - f (t 0) (t 2) x + f (t 0) (t 1) x = -(c t).val ⟨x, hx⟩ := by
  have (i : ι) : SigmaCompactSpace (U i) := TauCeti.Manifold.sigmaCompactSpace_opens 𝓘(ℝ, E) _
  obtain ⟨z, hz⟩ := ordinary_rep (toSingular (X := TopCat.of M) hU ℝ 2 (cl c hc))
  obtain ⟨b, q, h₁, h₂, h₃⟩ := CechSingular.exists_total_primitive hU c hc z hz
  obtain ⟨w, hw⟩ := exists_faceSum_of_periods_eq σ z fun u ↦ by
    rw [← hz] at h
    exact h u
  have hτ := integral_eq_faceSum_memberFunction σ h₁ hw
  choose α g hα hg using fun i ↦ exists_primitive_and_function _ (hτ i)
  refine ⟨α, fun i j x ↦ pointValue q ![i, j] x - memberValue g j x + memberValue g i x,
    fun i ↦ (closedForms.coe_mpullback _ _ _ _).symm.trans (hα i), fun i j s ↦ ?_,
    fun t x hx ↦ ?_⟩
  · have hj := hg j (includeSimplex inf_le_right s)
    have hi := hg i (includeSimplex inf_le_left s)
    rw [faceSum_include (U := U) g j inf_le_right s] at hj
    rw [faceSum_include (U := U) g i inf_le_left s] at hi
    have hs := memberFunction_sub h₂ w i j s
    have h₅ := integral_add_form s
      (SmoothForm.mpullback (Opens.inclusion inf_le_right) (contMDiff_inclusion _) (α j) -
        SmoothForm.mpullback (Opens.inclusion inf_le_left) (contMDiff_inclusion _) (α i))
      (SmoothForm.mpullback (Opens.inclusion inf_le_left) (contMDiff_inclusion _) (α i))
    rw [sub_add_cancel] at h₅
    have h₆ := integral_include (inf_le_right : U i ⊓ U j ≤ U j) s (α j)
    have h₇ := integral_include (inf_le_left : U i ⊓ U j ≤ U i) s (α i)
    linarith
  · have := pointValue_coboundary h₃ t x hx
    linear_combination this

end ComplexGeometry.Singular
