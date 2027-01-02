module

public import ComplexGeometryHRR.ChernWeil.SphereLine
public import ComplexGeometryHRR.ChernWeil.SplitDomain
public import AtiyahSinger.Topology.EvenCohomologyNaturality
public import AtiyahSinger.Topology.EvenCohomologyPolynomialEvaluation
public import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Trace classes of an orthogonal sum of lines

Let `p` be a projection and `F` the curvature of `2p dp - dp`. The class of `(i/2π)^k tr (p F^k)` is
pulled back from an open set of operators by a continuous map.
On a space with an orthogonal family of lines the class of the projection onto their sum is the
sum of the `k`-th powers of the first Chern classes. The space need not be a manifold.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti ComplexGeometry ComplexGeometry.Singular AtiyahSinger AtiyahSinger.ComplexBundle
open TopologicalSpace
open scoped Manifold ContDiff InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

section Manifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- The class of `(i/2π)^k tr (p F^k)` in the ring of even cohomology. -/
def powerClass (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯) (h : ∀ x, g x * g x = g x) (k : ℕ) :
    SingularEvenCohomology ℂ M :=
  singularEvenCohomologyOf ℂ M k (deRhamSingular E M (2 * k) ((Complex.I / (2 * Real.pi)) ^ k •
    traceClass (endTrace V) (endTrace_mul_comm V) (mulForm_ofFunction h) k))

theorem powerClass_congr {g g' : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯} (h : ∀ x, g x * g x = g x)
    (h' : ∀ x, g' x * g' x = g' x) (hg : ∀ x, g x = g' x) (k : ℕ) :
    powerClass g h k = powerClass g' h' k := by
  obtain rfl : g = g' := by
    ext1 x
    exact hg x
  rfl

/-- The classes are natural for smooth maps. -/
theorem powerClass_comp {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [T2Space N] [SigmaCompactSpace N] (f : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, E), M⟯)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯) (h : ∀ x, g x * g x = g x) (k : ℕ) :
    powerClass (g.comp f) (fun x ↦ h (f x)) k =
      singularEvenCohomologyPullback ℂ ⟨f, f.contMDiff.continuous⟩ (powerClass g h k) := by
  refine Eq.trans ?_ (singularEvenCohomologyPullback_of ℂ _ k _).symm
  refine congrArg (singularEvenCohomologyOf ℂ N k) ?_
  have ht : traceClass (endTrace V) (endTrace_mul_comm V)
        (mulForm_ofFunction (g := g.comp f) fun x ↦ h (f x)) k =
      complexDeRhamPullback f.contMDiff (2 * k)
        (traceClass (endTrace V) (endTrace_mul_comm V) (mulForm_ofFunction h) k) := by
    rw [pullback_traceClass]
    congr 1
    exact (pullback_ofFunction f g).symm
  refine Eq.trans ?_ (deRhamSingular_pullback f.contMDiff ((Complex.I / (2 * Real.pi)) ^ k •
    traceClass (endTrace V) (endTrace_mul_comm V) (mulForm_ofFunction h) k))
  exact congrArg (deRhamSingular F N (2 * k)) ((congrArg (_ • ·) ht).trans (map_smul _ _ _).symm)

/-- In rank one the classes are the powers of the first one. -/
theorem powerClass_rankOne (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯) (h : ∀ x, g x * g x = g x)
    (h1 : IsRankOne (endTrace V) (SmoothForm.ofFunction g)) (k : ℕ) :
    powerClass g h (k + 1) = powerClass g h 1 ^ (k + 1) := by
  induction k with
  | zero => rw [pow_one]
  | succ k ih =>
    rw [pow_succ, ← ih, powerClass, powerClass, powerClass, ← singularEvenCohomologyOf_cup]
    refine congrArg (singularEvenCohomologyOf ℂ M (k + 1 + 1)) ?_
    refine Eq.trans ?_ (deRhamSingular_product _ _)
    refine congrArg (deRhamSingular E M (2 * (k + 1 + 1))) ?_
    have hb (a : ComplexDeRham E M (2 * (k + 1))) (b : ComplexDeRham E M (2 * 1)) (c d : ℂ) :
        complexDeRhamProduct E M (2 * (k + 1)) (2 * 1) (c • a) (d • b) =
          (c * d) • complexDeRhamProduct E M (2 * (k + 1)) (2 * 1) a b := by
      rw [map_smul, LinearMap.map_smul₂, smul_smul, mul_comm c d]
    refine Eq.trans ?_ (hb _ _ _ _).symm
    rw [traceClass_succ _ _ _ h1 (k + 1), pow_one, ← pow_succ]

/-- The classes are additive on an orthogonal family. -/
theorem powerClass_sum {ι : Type*} [Fintype ι] {g : ι → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯}
    (h : ∀ i x, g i x * g i x = g i x) (ho : ∀ i j, i ≠ j → ∀ x, g i x * g j x = 0)
    (h1 : ∀ x, ∑ i, g i x = 1) (s : Finset ι) (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯)
    (hu : ∀ x, u x * u x = u x) (hs : ∀ x, u x = ∑ i ∈ s, g i x) (k : ℕ) :
    powerClass u hu k = ∑ i ∈ s, powerClass (g i) (h i) k := by
  have he : ∑ i ∈ s, SmoothForm.ofFunction (g i) = SmoothForm.ofFunction u := by
    refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    rw [smoothForm_sum_apply, ofFunction_val, hs]
    exact Finset.sum_congr rfl fun i _ ↦ ofFunction_val (g i) x v
  have ho' (i j : ι) (hij : i ≠ j) :
      mulForm (SmoothForm.ofFunction (g i)) (SmoothForm.ofFunction (g j)) = 0 := by
    refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    rw [mulForm_zero_right_apply, ofFunction_val, ofFunction_val, ho i j hij]
    rfl
  have ht := traceClass_sum (endTrace V) (endTrace_mul_comm V) (fun i ↦ mulForm_ofFunction (h i))
    ho' (fun x ↦ (Finset.sum_congr rfl fun i _ ↦ ofFunction_val (g i) x 0).trans (h1 x)) s
      (by rw [he, mulForm_ofFunction hu]) k
  have hc : traceClass (endTrace V) (endTrace_mul_comm V) (mulForm_ofFunction hu) k =
      ∑ i ∈ s, traceClass (endTrace V) (endTrace_mul_comm V) (mulForm_ofFunction (h i)) k := by
    rw [← ht]
    congr 1
    exact he.symm
  simp only [powerClass]
  rw [← map_sum, ← map_sum, hc, Finset.smul_sum]

end Manifold

/-- The universal class of degree `2k`, on the operators close to idempotents. -/
def universalPower (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (k : ℕ) : SingularEvenCohomology ℂ (nearIdempotents V) :=
  powerClass (nearRetraction V) (nearRetraction_idempotent V) k

omit [FiniteDimensional ℂ V] in
theorem mem_nearIdempotents {a : End V} (h : a * a = a) : a ∈ nearIdempotents V := by
  change ‖(4 : ℝ) • (a * a - a)‖ < 1
  rw [h, sub_self, smul_zero, norm_zero]
  exact zero_lt_one

/-- A continuous family of idempotents as a map to the operators close to idempotents. -/
def idempotentMap {Y : Type} [TopologicalSpace Y] (g : C(Y, End V)) (h : ∀ y, g y * g y = g y) :
    C(Y, nearIdempotents V) :=
  ⟨fun y ↦ ⟨g y, mem_nearIdempotents (h y)⟩, g.continuous.subtype_mk _⟩

theorem nearRetraction_apply {a : End V} (h : a * a = a) :
    nearRetraction V ⟨a, mem_nearIdempotents h⟩ = a := idempotentCorrection_eq a h

/-- The class of a smooth family is pulled back from the universal class. -/
theorem powerClass_eq_pullback {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯)
    (h : ∀ x, g x * g x = g x) (k : ℕ) : powerClass g h k = singularEvenCohomologyPullback ℂ
      (idempotentMap ⟨g, g.contMDiff.continuous⟩ h) (universalPower V k) := by
  let f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), nearIdempotents V⟯ :=
    ⟨fun x ↦ ⟨g x, mem_nearIdempotents (h x)⟩, (ContMDiff.subtypeVal_comp_iff _ _).mp g.contMDiff⟩
  refine Eq.trans ?_ (powerClass_comp f (nearRetraction V) (nearRetraction_idempotent V) k)
  exact powerClass_congr _ _ (fun x ↦ (nearRetraction_apply (h x)).symm) k

theorem evenPullback_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) {k : ℕ}
    (a : singularCohomology ℂ Z (2 * k)) : singularEvenCohomologyPullback ℂ f
      (singularEvenCohomologyPullback ℂ g (singularEvenCohomologyOf ℂ Z k a)) =
        singularEvenCohomologyPullback ℂ (g.comp f) (singularEvenCohomologyOf ℂ Z k a) := by
  rw [singularEvenCohomologyPullback_of, singularEvenCohomologyPullback_of,
    singularEvenCohomologyPullback_of, pullback_comp_apply]

/-- Families of idempotents with the same images have the same class. -/
theorem pullback_universalPower_eq {Y : Type} [TopologicalSpace Y] (f g : C(Y, End V))
    (hf : ∀ y, f y * f y = f y) (hg : ∀ y, g y * g y = g y) (h₁ : ∀ y, f y * g y = g y)
    (h₂ : ∀ y, g y * f y = f y) (k : ℕ) :
    singularEvenCohomologyPullback ℂ (idempotentMap f hf) (universalPower V k) =
      singularEvenCohomologyPullback ℂ (idempotentMap g hg) (universalPower V k) := by
  have hi (t : ℝ) (y : Y) : (f y + t • (g y - f y)) * (f y + t • (g y - f y)) =
      f y + t • (g y - f y) := by
    have h₃ : (g y - f y) * f y = 0 := by rw [sub_mul, h₂, hf, sub_self]
    have h₄ : f y * (g y - f y) = g y - f y := by rw [mul_sub, h₁, hf]
    have h₅ : (g y - f y) * (g y - f y) = 0 := by
      rw [mul_sub, h₃, sub_mul, hg, h₁, sub_self, sub_self]
    rw [add_mul, mul_add, mul_add, hf, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, h₄, h₃,
      mul_smul_comm, h₅, smul_zero, smul_zero, add_zero, add_zero]
  let H : ContinuousMap.Homotopy (idempotentMap f hf) (idempotentMap g hg) :=
    { toFun := fun p ↦ ⟨f p.2 + (p.1 : ℝ) • (g p.2 - f p.2), mem_nearIdempotents (hi _ _)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      map_zero_left := fun y ↦ Subtype.ext (by simp [idempotentMap])
      map_one_left := fun y ↦ Subtype.ext (by simp [idempotentMap]) }
  rw [universalPower, powerClass, singularEvenCohomologyPullback_of,
    singularEvenCohomologyPullback_of, singularCohomologyPullback_homotopic ℂ H]

/-- An idempotent of trace one has rank one. -/
theorem mul_mul_of_trace_eq_one {a : End V} (h : a * a = a) (ht : endTrace V a = 1) (b : End V) :
    a * b * a = endTrace V (a * b) • a := by
  have hi : IsIdempotentElem (a : V →ₗ[ℂ] V) := LinearMap.ext fun w ↦ DFunLike.congr_fun h w
  have hf : Module.finrank ℂ (LinearMap.range (a : V →ₗ[ℂ] V)) = 1 := by
    have h' := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
    exact_mod_cast h'.symm.trans ht
  obtain ⟨⟨s, hs⟩, hs0, hspan⟩ := finrank_eq_one_iff'.mp hf
  have has : a s = s := by
    obtain ⟨w, rfl⟩ := hs
    exact DFunLike.congr_fun h w
  have hr (w : V) : ∃ c : ℂ, a w = c • s := by
    obtain ⟨c, hc⟩ := hspan ⟨a w, w, rfl⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  obtain ⟨c, hc⟩ := hr (b s)
  have he : a * b * a = c • a := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    obtain ⟨d, hd⟩ := hr w
    change a (b (a w)) = c • a w
    rw [hd, map_smul, map_smul, hc, smul_comm]
  have hct : endTrace V (a * b) = c := by
    have h' := congrArg (endTrace V) he
    rw [endTrace_mul_comm, ← mul_assoc, h, map_smul, ht, smul_eq_mul, mul_one] at h'
    exact h'
  rw [he, hct]

/-- The operators that split into `r` lines and a remainder. -/
def splitLines (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (r : ℕ) : Opens (End V) :=
  ⟨{T | T ∈ splitDomain (End V) r ∧ ∀ i, ‖endTrace V (nodeProj r i T) - 1‖ < 1 / 2}, by
    refine isOpen_iff_mem_nhds.mpr fun T hT ↦ ?_
    refine Filter.Eventually.and ((isOpen_splitDomain r).mem_nhds hT.1)
      (Filter.eventually_all.mpr fun i ↦ ?_)
    have hc : ContinuousAt (fun T ↦ ‖endTrace V (nodeProj r i T) - 1‖) T :=
      (((endTrace V).continuous.continuousAt.comp
        (contDiffAt_nodeProj i (hT.1.1 i)).continuousAt).sub continuousAt_const).norm
    exact hc.eventually_lt continuousAt_const (hT.2 i)⟩

theorem trace_nodeProj {r : ℕ} (T : splitLines V r) (i : Fin r) :
    endTrace V (nodeProj r i T.val) = 1 := by
  have hi := nodeProj_idempotent T.property.1 i
  have hl : IsIdempotentElem ((nodeProj r i T.val : End V) : V →ₗ[ℂ] V) :=
    LinearMap.ext fun w ↦ DFunLike.congr_fun hi.eq w
  have ht : endTrace V (nodeProj r i T.val) =
      (Module.finrank ℂ (LinearMap.range ((nodeProj r i T.val : End V) : V →ₗ[ℂ] V)) : ℂ) :=
    (LinearMap.IsIdempotentElem.isProj_range _ hl).trace
  have hn := T.property.2 i
  rw [ht] at hn ⊢
  set m := Module.finrank ℂ (LinearMap.range ((nodeProj r i T.val : End V) : V →ₗ[ℂ] V))
  have h' : ‖((m : ℝ) - 1 : ℝ)‖ < 1 / 2 := by
    rw [← Complex.norm_real]
    push_cast
    exact hn
  rw [Real.norm_eq_abs, abs_lt] at h'
  have h₁ : 0 < m := by
    have : (0 : ℝ) < m := by linarith [h'.1]
    exact_mod_cast this
  have h₂ : m < 2 := by
    have : (m : ℝ) < 2 := by linarith [h'.2]
    exact_mod_cast this
  have : m = 1 := by omega
  rw [this, Nat.cast_one]

instance (r : ℕ) : SigmaCompactSpace (splitLines V r) :=
  TauCeti.Manifold.sigmaCompactSpace_opens 𝓘(ℝ, End V) _

/-- The projection onto the `i`-th line, as a smooth function. -/
def nodeFunction {r : ℕ} (i : Fin r) :
    C^∞⟮𝓘(ℝ, End V), splitLines V r; 𝓘(ℝ, End V), End V⟯ :=
  ⟨fun T ↦ nodeProj r i T.val, fun T ↦ by
    have h : ContMDiffAt 𝓘(ℝ, End V) 𝓘(ℝ, End V) ∞ (nodeProj r i) T.val :=
      (contDiffAt_nodeProj i (T.property.1.1 i)).contMDiffAt
    exact h.comp T contMDiff_subtypeVal.contMDiffAt⟩

theorem nodeFunction_idempotent {r : ℕ} (i : Fin r) (T : splitLines V r) :
    nodeFunction i T * nodeFunction i T = nodeFunction i T :=
  (nodeProj_idempotent T.property.1 i).eq

/-- The projection onto the sum of the lines. -/
def nodeSum (r : ℕ) : C^∞⟮𝓘(ℝ, End V), splitLines V r; 𝓘(ℝ, End V), End V⟯ :=
  ⟨fun T ↦ ∑ i, nodeFunction i T, contMDiff_finsetSum fun i _ ↦ (nodeFunction i).contMDiff⟩

theorem nodeSum_idempotent {r : ℕ} (T : splitLines V r) :
    nodeSum r T * nodeSum r T = nodeSum r T := by
  change (∑ i, nodeProj r i T.val) * (∑ i, nodeProj r i T.val) = ∑ i, nodeProj r i T.val
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · exact nodeProj_idempotent T.property.1 i
  · exact fun j _ hj ↦ nodeProj_orthogonal T.property.1 hj.symm
  · simp

/-- On the split domain the class is the sum of the powers of the classes of the lines. -/
theorem powerClass_nodeSum (r k : ℕ) :
    powerClass (nodeSum (V := V) r) nodeSum_idempotent (k + 1) = ∑ i, powerClass (nodeFunction i)
      (nodeFunction_idempotent i) 1 ^ (k + 1) := by
  let c : C^∞⟮𝓘(ℝ, End V), splitLines V r; 𝓘(ℝ, End V), End V⟯ :=
    ⟨fun T ↦ 1 - nodeSum r T, contMDiff_const.sub (nodeSum r).contMDiff⟩
  let G (i : Option (Fin r)) : C^∞⟮𝓘(ℝ, End V), splitLines V r; 𝓘(ℝ, End V), End V⟯ :=
    i.elim c fun i ↦ nodeFunction i
  have hf (i : Fin r) (T : splitLines V r) := nodeFunction_idempotent i T
  have hfs (i : Fin r) (T : splitLines V r) : nodeFunction i T * nodeSum r T =
      nodeFunction i T := by
    change nodeFunction i T * ∑ j, nodeFunction j T = _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact hf i T
    · exact fun j _ hj ↦ nodeProj_orthogonal T.property.1 hj.symm
    · simp
  have hsf (i : Fin r) (T : splitLines V r) : nodeSum r T * nodeFunction i T =
      nodeFunction i T := by
    change (∑ j, nodeFunction j T) * nodeFunction i T = _
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · exact hf i T
    · exact fun j _ hj ↦ nodeProj_orthogonal T.property.1 hj
    · simp
  have hG (i : Option (Fin r)) (T : splitLines V r) : G i T * G i T = G i T := by
    cases i with
    | none =>
      change (1 - nodeSum r T) * (1 - nodeSum r T) = 1 - nodeSum r T
      rw [mul_sub, mul_one, sub_mul, one_mul, nodeSum_idempotent, sub_self, sub_zero]
    | some i => exact hf i T
  have ho (i j : Option (Fin r)) (hij : i ≠ j) (T : splitLines V r) : G i T * G j T = 0 := by
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some j =>
        change (1 - nodeSum r T) * nodeFunction j T = 0
        rw [sub_mul, one_mul, hsf, sub_self]
    | some i =>
      cases j with
      | none =>
        change nodeFunction i T * (1 - nodeSum r T) = 0
        rw [mul_sub, mul_one, hfs, sub_self]
      | some j => exact nodeProj_orthogonal T.property.1 fun h ↦ hij (congrArg some h)
  have h1 (T : splitLines V r) : ∑ i, G i T = 1 := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  have h := powerClass_sum hG ho h1 (Finset.univ.map Function.Embedding.some) (nodeSum r)
    nodeSum_idempotent (fun T ↦ by rw [Finset.sum_map]; rfl) (k + 1)
  rw [h, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ powerClass_rankOne (nodeFunction i) (hf i) (fun T b ↦ ?_) k
  have hv : (SmoothForm.ofFunction (nodeFunction i)).val T 0 = nodeProj r i T.val := by
    rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    rfl
  rw [hv]
  exact mul_mul_of_trace_eq_one (hf i T) (trace_nodeProj T i) b

/-- The first Chern class of the pulled back tautological line, in the ring of even cohomology. -/
def lineRoot {Y : Type} [TopologicalSpace Y] (q : C(Y, LineSpace V)) : SingularEvenCohomology ℂ Y :=
  singularEvenCohomologyOf ℂ Y 1 (complexClass (singularCohomologyPullback ℤ q 2
    (HermitianProjectiveSpace.tautologicalChernRoot V)))

/-- **The class of the projection onto an orthogonal sum of lines is the sum of the powers of the
first Chern classes of the lines.** -/
theorem pullback_universalPower_lines (hV : 2 ≤ Module.finrank ℂ V) {Y : Type} [TopologicalSpace Y]
    {r : ℕ} (q : Fin r → C(Y, LineSpace V)) (ho : ∀ i j, i ≠ j → ∀ y, (q i y).val * (q j y).val = 0)
    (u : C(Y, End V)) (hu : ∀ y, u y * u y = u y) (hs : ∀ y, u y = ∑ i, (q i y).val) (k : ℕ) :
    singularEvenCohomologyPullback ℂ (idempotentMap u hu) (universalPower V (k + 1)) =
      ∑ i, lineRoot (q i) ^ (k + 1) := by
  let p (y : Y) (i : Fin r) : End V := (q i y).val
  have hp (y : Y) (i : Fin r) : IsIdempotentElem (p y i) := (q i y).property.1
  have hsplit (y : Y) := flag_mem_splitDomain (p y) (hp y) fun i j hij ↦ ho i j hij y
  let T : C(Y, splitLines V r) := ⟨fun y ↦ ⟨∑ i : Fin r, (((i : ℕ) : ℝ) + 1) • p y i,
    (hsplit y).1, fun i ↦ by
      have ht : endTrace V (p y i) = 1 := by
        have hl : IsIdempotentElem (p y i : V →ₗ[ℂ] V) :=
          LinearMap.ext fun w ↦ DFunLike.congr_fun (hp y i).eq w
        have h' := (LinearMap.IsIdempotentElem.isProj_range _ hl).trace
        have hr : Module.finrank ℂ (LinearMap.range (p y i : V →ₗ[ℂ] V)) = 1 :=
          (q i y).property.2.1
        rw [hr, Nat.cast_one] at h'
        exact h'
      rw [(hsplit y).2 i, ht, sub_self, norm_zero]
      norm_num⟩, by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have hc : Continuous fun y ↦ p y i := continuous_subtypeVal.comp (q i).continuous
    exact Continuous.const_smul hc (((i : ℕ) : ℝ) + 1)⟩
  have hT (y : Y) (i : Fin r) : nodeFunction i (T y) = p y i := (hsplit y).2 i
  have hsum := congrArg (singularEvenCohomologyPullback ℂ T) (powerClass_nodeSum (V := V) r k)
  rw [map_sum, powerClass_eq_pullback, universalPower, powerClass, evenPullback_comp] at hsum
  have h₁ : (idempotentMap ⟨nodeSum r, (nodeSum (V := V) r).contMDiff.continuous⟩
      nodeSum_idempotent).comp T = idempotentMap u hu := by
    ext1 y
    refine Subtype.ext ?_
    change ∑ i, nodeFunction i (T y) = u y
    rw [hs]
    exact Finset.sum_congr rfl fun i _ ↦ hT y i
  rw [h₁] at hsum
  refine hsum.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_pow]
  congr 1
  rw [powerClass_eq_pullback, universalPower, powerClass, evenPullback_comp]
  have h₂ : (idempotentMap ⟨nodeFunction i, (nodeFunction (V := V) i).contMDiff.continuous⟩
      (nodeFunction_idempotent i)).comp T = (projectiveInclusion V).comp (q i) := by
    ext1 y
    exact Subtype.ext (hT y i)
  rw [h₂, singularEvenCohomologyPullback_of, lineRoot, complexClass_pullback,
    ← universal_firstTraceClass hV, pullback_comp_apply, firstTraceClass]
  simp only [pow_one]

end IndexInterop.ChernWeil
