module

public import TauCeti.Analysis.Calculus.DifferentialForm.Simplex
public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
public import TauCeti.Analysis.Calculus.DifferentialForm.Pullback
public import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

/-!
# Pullbacks of forms along affine maps of simplices

The exterior derivative, the Poincaré lemma and integrability for forms on the standard simplex,
in the form needed for exterior products of two pullbacks.
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.Singular
open TauCeti MeasureTheory ContinuousAlternatingMap

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- Forms of degree `k` on Euclidean space. -/
abbrev FlatForm (P k : ℕ) := (𝔼 P) → (𝔼 P) [⋀^Fin k]→L[ℝ] ℝ

/-- The pullback of a form along the affine map of a vertex map. -/
def vertexPullback {p P k : ℕ} (a : Fin (p + 1) → Fin (P + 1)) (φ : FlatForm P k) : FlatForm p k :=
  fun x ↦ (φ (simplexMapAmbient a x)).compContinuousLinearMap (simplexMapAmbient a).contLinear

/-- The affine extension of the barycentric weights of a point. -/
def ambientWeight {p : ℕ} (x : 𝔼 p) : Fin (p + 1) → ℝ :=
  Fin.cons (1 - ∑ k, x k) fun k ↦ x k

private theorem sum_ambientWeight {p : ℕ} (x : 𝔼 p) : ∑ i, ambientWeight x i = 1 := by
  simp [ambientWeight, Fin.sum_univ_succ]

/-- The weights are pushed forward along vertex maps. -/
private theorem ambientWeight_simplexMapAmbient {p q : ℕ} (a : Fin (p + 1) → Fin (q + 1)) (x : 𝔼 p)
    (k : Fin (q + 1)) :
    ambientWeight (simplexMapAmbient a x) k = ∑ i with a i = k, ambientWeight x i := by
  have hs (j : Fin q) : ambientWeight (simplexMapAmbient a x) j.succ =
      ∑ i with a i = j.succ, ambientWeight x i := simplexMapAmbient_apply a x j
  cases k using Fin.cases with
  | succ j => exact hs j
  | zero =>
    have h₁ := sum_ambientWeight (simplexMapAmbient a x)
    have h₂ : ∑ k, ∑ i with a i = k, ambientWeight x i = 1 :=
      (Finset.sum_fiberwise _ _ _).trans (sum_ambientWeight x)
    rw [Fin.sum_univ_succ] at h₁ h₂
    simp only [hs] at h₁
    linarith

theorem simplexMapAmbient_comp {p q r : ℕ} (a : Fin (p + 1) → Fin (q + 1))
    (b : Fin (q + 1) → Fin (r + 1)) (x : 𝔼 p) :
    simplexMapAmbient (b ∘ a) x = simplexMapAmbient b (simplexMapAmbient a x) := by
  ext j
  refine (simplexMapAmbient_apply _ _ _).trans (Eq.trans ?_ (simplexMapAmbient_apply _ _ _).symm)
  change ∑ i with b (a i) = j.succ, ambientWeight x i =
    ∑ k with b k = j.succ, ambientWeight (simplexMapAmbient a x) k
  simp only [ambientWeight_simplexMapAmbient]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun i _ ↦ ⟨a i, i⟩) (fun s _ ↦ s.2) ?_ ?_ ?_ ?_ ?_ <;> simp
  · rintro ⟨k, i⟩ h₁ h₂
    simp_all
  · rintro ⟨k, i⟩ h₁ h₂
    simp_all

private theorem contLinear_simplexMapAmbient_comp {p q r : ℕ} (a : Fin (p + 1) → Fin (q + 1))
    (b : Fin (q + 1) → Fin (r + 1)) : (simplexMapAmbient (b ∘ a)).contLinear =
      (simplexMapAmbient b).contLinear.comp (simplexMapAmbient a).contLinear := by
  have h : simplexMapAmbient (b ∘ a) = (simplexMapAmbient b).comp (simplexMapAmbient a) :=
    ContinuousAffineMap.ext fun x ↦ simplexMapAmbient_comp a b x
  rw [h]
  rfl

theorem vertexPullback_comp {p q r k : ℕ} (a : Fin (p + 1) → Fin (q + 1))
    (b : Fin (q + 1) → Fin (r + 1)) (φ : FlatForm r k) :
    vertexPullback (b ∘ a) φ = vertexPullback a (vertexPullback b φ) := by
  funext x
  ext v
  simp only [vertexPullback, simplexMapAmbient_comp, contLinear_simplexMapAmbient_comp]
  rfl

theorem vertexPullback_id {p k : ℕ} (φ : FlatForm p k) : vertexPullback id φ = φ := by
  have h (x : 𝔼 p) : simplexMapAmbient (id : Fin (p + 1) → Fin (p + 1)) x = x := by
    ext j
    refine (simplexMapAmbient_apply _ _ _).trans ?_
    simp [Finset.filter_eq']
  have hc : simplexMapAmbient (id : Fin (p + 1) → Fin (p + 1)) = ContinuousAffineMap.id ℝ (𝔼 p) :=
    ContinuousAffineMap.ext h
  funext x
  simp only [vertexPullback, h]
  rw [hc]
  rfl

/-- The integral of a form of top degree over the standard simplex. -/
def flatIntegral {p : ℕ} (φ : FlatForm p p) : ℝ :=
  ∫ x in fullSimplex p, φ x fun i ↦ EuclideanSpace.single i 1

/-- The integral over a simplex of the product of two pulled back forms. -/
def flatWedgeIntegral {P Q k l n : ℕ} (h : k + l = n) (φ : FlatForm P k) (ψ : FlatForm Q l)
    (a : Fin (n + 1) → Fin (P + 1)) (b : Fin (n + 1) → Fin (Q + 1)) : ℝ :=
  ∫ x in fullSimplex n, wedge (vertexPullback a φ x) (vertexPullback b ψ x)
    fun i ↦ EuclideanSpace.single (Fin.cast h i) 1

theorem contDiffOn_vertexPullback {p P k : ℕ} (a : Fin (p + 1) → Fin (P + 1)) {φ : FlatForm P k}
    {r : ℕ∞} (h : ContDiffOn ℝ r φ (fullSimplex P)) :
    ContDiffOn ℝ r (vertexPullback a φ) (fullSimplex p) := by
  have hc : ContDiffOn ℝ r (fun x ↦ φ (simplexMapAmbient a x)) (fullSimplex p) :=
    h.comp (simplexMapAmbient a).contDiff.contDiffOn (mapsTo_simplexMapAmbient a)
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (F := ℝ) (ι := Fin k) (simplexMapAmbient a).contLinear).contDiff.comp_contDiffOn hc

private theorem extDerivWithin_vertexPullback {p P k : ℕ} (a : Fin (p + 1) → Fin (P + 1))
    {φ : FlatForm P k} (h : ContDiffOn ℝ 1 φ (fullSimplex P)) {x : 𝔼 p} (hx : x ∈ fullSimplex p) :
    extDerivWithin (vertexPullback a φ) (fullSimplex p) x =
      vertexPullback a (extDerivWithin φ (fullSimplex P)) x := by
  have hu := uniqueDiffOn_fullSimplex p
  have hf (y : 𝔼 p) (hy : y ∈ fullSimplex p) :
      fderivWithin ℝ (simplexMapAmbient a) (fullSimplex p) y = (simplexMapAmbient a).contLinear :=
    (simplexMapAmbient a).hasFDerivWithinAt.fderivWithin (hu y hy)
  have hp := extDerivWithin_pullback_of_preimage_mem_nhdsWithin (r := ⊤) (ω := φ)
    (t := fullSimplex P) (f := simplexMapAmbient a) (s := fullSimplex p) (x := x)
    ((h.differentiableOn one_ne_zero) _ (mapsTo_simplexMapAmbient a hx))
    (simplexMapAmbient a).contDiff.contDiffWithinAt le_top hu
    (by rw [closure_interior_fullSimplex]; exact hx) hx
    (Filter.mem_of_superset self_mem_nhdsWithin (mapsTo_simplexMapAmbient a))
  rw [hf x hx] at hp
  refine Eq.trans ?_ hp
  exact extDerivWithin_congr (fun y hy ↦ by rw [hf y hy]; rfl) (by rw [hf x hx]; rfl)

/-- The exterior derivative of a product of pullbacks, evaluated on a tuple. -/
theorem extDerivWithin_wedge_vertexPullback {P Q k l n : ℕ} {φ : FlatForm P k} {ψ : FlatForm Q l}
    (hφ : ContDiffOn ℝ 1 φ (fullSimplex P)) (hψ : ContDiffOn ℝ 1 ψ (fullSimplex Q))
    (a : Fin (n + 1) → Fin (P + 1)) (b : Fin (n + 1) → Fin (Q + 1)) {x : 𝔼 n}
    (hx : x ∈ fullSimplex n) (v : Fin (k + l + 1) → 𝔼 n) :
    extDerivWithin (fun y ↦ wedge (vertexPullback a φ y) (vertexPullback b ψ y))
        (fullSimplex n) x v =
      wedge (vertexPullback a (extDerivWithin φ (fullSimplex P)) x) (vertexPullback b ψ x)
          (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
        (-1 : ℝ) ^ k * wedge (vertexPullback a φ x)
          (vertexPullback b (extDerivWithin ψ (fullSimplex Q)) x)
          (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) := by
  have hd {m R : ℕ} (c : Fin (n + 1) → Fin (R + 1)) {ω : FlatForm R m}
      (hω : ContDiffOn ℝ 1 ω (fullSimplex R)) :
      DifferentiableWithinAt ℝ (vertexPullback c ω) (fullSimplex n) x :=
    (contDiffOn_vertexPullback (r := 1) c hω).differentiableOn one_ne_zero x hx
  have h := extDerivWithin_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (uniqueDiffOn_fullSimplex n x hx) (hd a hφ) (hd b hψ) v
  rw [extDerivWithin_vertexPullback a hφ hx, extDerivWithin_vertexPullback b hψ hx] at h
  simpa only [wedge_def, smul_eq_mul] using h

theorem contDiffOn_wedge {p k l : ℕ} {r : ℕ∞} {φ : FlatForm p k} {ψ : FlatForm p l}
    (hφ : ContDiffOn ℝ r φ (fullSimplex p)) (hψ : ContDiffOn ℝ r ψ (fullSimplex p)) :
    ContDiffOn ℝ r (fun x ↦ wedge (φ x) (ψ x)) (fullSimplex p) := by
  have h := ((pairedWedgeCLM (E := 𝔼 p) (k := k) (l := l)
    (ContinuousLinearMap.mul ℝ ℝ)).contDiff.comp_contDiffOn hφ).clm_apply hψ
  refine h.congr fun x _ ↦ ?_
  rw [wedge_def]
  exact (pairedWedgeCLM_apply _ _ _).symm

theorem wedge_compContinuousLinearMap {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {k l : ℕ} (φ : W [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : W [⋀^Fin l]→L[ℝ] ℝ) (L : V →L[ℝ] W) (v : Fin (k + l) → V) :
    wedge (φ.compContinuousLinearMap L) (ψ.compContinuousLinearMap L) v =
      wedge φ ψ fun i ↦ L (v i) := by
  rw [wedge_def, wedge_def, pairedWedge_apply, pairedWedge_apply]
  rfl

theorem continuousOn_extDerivWithin {p k : ℕ} {φ : FlatForm p k}
    (hφ : ContDiffOn ℝ 1 φ (fullSimplex p)) :
    ContinuousOn (extDerivWithin φ (fullSimplex p)) (fullSimplex p) := fun x hx ↦
  (contDiffWithinAt_extDerivWithin (r := 0) (hφ x hx) (uniqueDiffOn_fullSimplex p) (by simp)
    hx).continuousWithinAt

/-- The product of two pulled back continuous forms is integrable. -/
theorem integrableOn_wedge_vertexPullback {P Q k l n : ℕ} {φ : FlatForm P k} {ψ : FlatForm Q l}
    (hφ : ContinuousOn φ (fullSimplex P)) (hψ : ContinuousOn ψ (fullSimplex Q))
    (a : Fin (n + 1) → Fin (P + 1)) (b : Fin (n + 1) → Fin (Q + 1)) (v : Fin (k + l) → 𝔼 n) :
    IntegrableOn (fun x ↦ wedge (vertexPullback a φ x) (vertexPullback b ψ x) v)
      (fullSimplex n) := by
  have h : ContinuousOn (fun x ↦ wedge (vertexPullback a φ x) (vertexPullback b ψ x))
      (fullSimplex n) := (contDiffOn_wedge (r := 0)
    (contDiffOn_vertexPullback a (contDiffOn_zero.mpr hφ))
      (contDiffOn_vertexPullback b (contDiffOn_zero.mpr hψ))).continuousOn
  refine ContinuousOn.integrableOn_compact (isCompact_fullSimplex n) ?_
  exact (ContinuousAlternatingMap.apply ℝ (𝔼 n) ℝ v).continuous.comp_continuousOn h

/-- Forms of degree above the dimension vanish. -/
theorem flatForm_eq_zero {p k : ℕ} (h : p < k) (φ : FlatForm p k) (x : 𝔼 p) : φ x = 0 := by
  ext v
  refine (φ x).toAlternatingMap.map_linearDependent v fun hv ↦ ?_
  have := hv.fintype_card_le_finrank
  simp at this
  omega

/-- A `C¹` form of top positive degree on the simplex has a `C¹` primitive there. -/
theorem FlatForm.exists_primitive {p : ℕ} {φ : FlatForm (p + 1) (p + 1)}
    (hφ : ContDiffOn ℝ 1 φ (fullSimplex (p + 1))) : ∃ α : FlatForm (p + 1) p,
      ContDiffOn ℝ 1 α (fullSimplex (p + 1)) ∧
        ∀ x ∈ fullSimplex (p + 1), extDerivWithin α (fullSimplex (p + 1)) x = φ x := by
  have hc := convex_fullSimplex (p + 1)
  have hu := uniqueDiffOn_fullSimplex (p + 1)
  have h0 := zero_mem_fullSimplex (p + 1)
  exact ⟨poincareHomotopy 0 φ, hc.contDiffOn_poincareHomotopy hu h0 (r := 1) hφ,
    fun x hx ↦ hc.extDerivWithin_poincareHomotopy hu h0 hφ
      (fun y _ ↦ flatForm_eq_zero (by omega) _ y) hx⟩

end ComplexGeometry.Singular
