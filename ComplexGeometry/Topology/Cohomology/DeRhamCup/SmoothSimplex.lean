module

public import ComplexGeometry.Topology.Cohomology.DeRhamCup.ShuffleIntegral
public import TauCeti.Geometry.Manifold.SmoothSingular.Stokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic

/-!
# The product of two forms on pairs of smooth simplices

For a form on each of two manifolds, a pair of smooth simplices of the same dimension has a value:
the integral of the exterior product of the two pullbacks. No smooth structure on the product of
the manifolds is needed.
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.Singular
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial SSet
open TauCeti MeasureTheory
open scoped Manifold ContDiff

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The pullback of a form along a smooth simplex. -/
def simplexForm {p k : ℕ} (φ : RoughForm I M ℝ k) (σ : SmoothSimplex I M p) : FlatForm p k :=
  mpullbackWithin 𝓘(ℝ, 𝔼 p) I σ.extension (fullSimplex p) φ

theorem integral_eq_flatIntegral {p : ℕ} (φ : RoughForm I M ℝ p) (σ : SmoothSimplex I M p) :
    σ.integral φ = flatIntegral (simplexForm φ σ) :=
  SmoothSimplex.integral_def σ φ

theorem simplexForm_map {p q k : ℕ} (φ : RoughForm I M ℝ k) (σ : SmoothSimplex I M p)
    (f : ⦋q⦌ ⟶ ⦋p⦌) {y : 𝔼 q} (hy : y ∈ fullSimplex q) :
    simplexForm φ ((smoothSingularSubcomplex I M : SSet).map f.op σ) y =
      vertexPullback f.toOrderHom (simplexForm φ σ) y := by
  let L := simplexMapAmbient f.toOrderHom
  have hg (x : 𝔼 q) (hx : x ∈ fullSimplex q) :
      SmoothSimplex.extension ((smoothSingularSubcomplex I M : SSet).map f.op σ) x =
        (σ.extension ∘ L) x := by
    rw [SmoothSimplex.extension_coe _ ⟨x, hx⟩, σ.toContinuousMap_map_apply, Function.comp_apply,
      ← σ.extension_coe ⟨L x, mapsTo_simplexMapAmbient _ hx⟩]
  refine (mpullbackWithin_congr hg hy φ).trans ?_
  exact mpullbackWithin_comp_simplexMapAmbient f.toOrderHom hy
    ((σ.contMDiffOn_extension (L y) (mapsTo_simplexMapAmbient _ hy)).mdifferentiableWithinAt
      (by simp)) φ

theorem contDiffOn_simplexForm [IsManifold I 1 M] {p k : ℕ} {φ : RoughForm I M ℝ k}
    (hφ : IsSmoothForm I 1 φ) (σ : SmoothSimplex I M p) :
    ContDiffOn ℝ 1 (simplexForm φ σ) (fullSimplex p) :=
  σ.contDiffOn_mpullbackWithin (n := 1) hφ σ.extension_coe

theorem extDerivWithin_simplexForm [IsManifold I 2 M] {p k : ℕ} {φ : RoughForm I M ℝ k}
    (hφ : IsSmoothForm I 1 φ) (σ : SmoothSimplex I M p) {x : 𝔼 p} (hx : x ∈ fullSimplex p) :
    extDerivWithin (simplexForm φ σ) (fullSimplex p) x = simplexForm (mextDeriv φ) σ x :=
  extDerivWithin_mpullbackWithin ((σ.contMDiffOn_extension x hx).of_le (by simp))
    (uniqueDiffOn_fullSimplex p) (by rw [closure_interior_fullSimplex]; exact hx) hx
    (((isSmoothForm_def _ _).mp hφ _).mdifferentiableAt one_ne_zero)

theorem simplexForm_zero {p k : ℕ} (σ : SmoothSimplex I M p) :
    simplexForm (0 : RoughForm I M ℝ k) σ = 0 :=
  map_zero (mpullbackWithin 𝓘(ℝ, 𝔼 p) I σ.extension (fullSimplex p))

/-- Pullback along a smooth simplex preserves the exterior product. -/
theorem simplexForm_wedge {p k l : ℕ} (φ : RoughForm I M ℝ k) (ψ : RoughForm I M ℝ l)
    (σ : SmoothSimplex I M p) (x : 𝔼 p) :
    simplexForm (φ.wedge ψ) σ x =
      ContinuousAlternatingMap.wedge (simplexForm φ σ x) (simplexForm ψ σ x) := by
  have hb {m : ℕ} (θ : RoughForm I M ℝ m) : simplexForm θ σ x =
      bundleMpullbackWithin 𝓘(ℝ, 𝔼 p) I σ.extension (fullSimplex p) θ x := by
    rw [simplexForm]
    ext w
    simp only [mpullbackWithin_apply, bundleMpullbackWithin_apply]
  rw [hb, hb, hb, RoughForm.wedge_def, bundleMpullbackWithin_roughFormWedgeWith,
    RoughForm.wedgeWith_apply']
  exact (ContinuousAlternatingMap.wedge_def (E := 𝔼 p) _ _).symm

variable {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]

/-- The value of the product of two forms on a pair of smooth simplices. -/
def productValue {k l n : ℕ} (h : k + l = n) (φ : RoughForm I M ℝ k) (ψ : RoughForm J N ℝ l)
    (z : ((smoothSingularSubcomplex I M : SSet) ⊗
      (smoothSingularSubcomplex J N : SSet) : SSet) _⦋n⦌) : ℝ :=
  flatWedgeIntegral h (simplexForm φ z.1) (simplexForm ψ z.2) id id

private theorem productValue_eq {k l n P Q : ℕ} (h : k + l = n) (φ : RoughForm I M ℝ k)
    (ψ : RoughForm J N ℝ l) (σ : SmoothSimplex I M P) (τ : SmoothSimplex J N Q)
    (f : ⦋n⦌ ⟶ ⦋P⦌) (g : ⦋n⦌ ⟶ ⦋Q⦌)
    (z : ((smoothSingularSubcomplex I M : SSet) ⊗
      (smoothSingularSubcomplex J N : SSet) : SSet) _⦋n⦌)
    (hσ : z.1 = (smoothSingularSubcomplex I M : SSet).map f.op σ)
    (hτ : z.2 = (smoothSingularSubcomplex J N : SSet).map g.op τ) :
    productValue h φ ψ z =
      flatWedgeIntegral h (simplexForm φ σ) (simplexForm ψ τ) f.toOrderHom g.toOrderHom := by
  rw [productValue, flatWedgeIntegral, flatWedgeIntegral, hσ, hτ, vertexPullback_id,
    vertexPullback_id]
  refine setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet fun x hx ↦ ?_
  simp only [simplexForm_map _ _ _ hx]

/-- The value on the pairs of simplices that come from one pair of smooth simplices. -/
theorem productValue_map {k l n P Q : ℕ} (h : k + l = n) (φ : RoughForm I M ℝ k)
    (ψ : RoughForm J N ℝ l) (σ : SmoothSimplex I M P) (τ : SmoothSimplex J N Q)
    (z : ((Δ[P] : SSet.{0}) ⊗ Δ[Q] : SSet.{0}) _⦋n⦌) :
    productValue h φ ψ ((SSet.yonedaEquiv.symm σ ⊗ₘ SSet.yonedaEquiv.symm τ).app _ z) =
      wedgeValue h (simplexForm φ σ) (simplexForm ψ τ) z :=
  productValue_eq h φ ψ σ τ (SSet.stdSimplex.objEquiv z.1) (SSet.stdSimplex.objEquiv z.2) _ rfl rfl

/-- The product of two closed forms is a cocycle on pairs of simplices. -/
theorem sum_faces_productValue [IsManifold I 2 M] [IsManifold J 2 N] {k l n : ℕ} (h : k + l = n)
    {φ : RoughForm I M ℝ k} {ψ : RoughForm J N ℝ l} (hφ : IsSmoothForm I 1 φ)
    (hψ : IsSmoothForm J 1 ψ) (hφ' : mextDeriv φ = 0) (hψ' : mextDeriv ψ = 0)
    (z : ((smoothSingularSubcomplex I M : SSet) ⊗
      (smoothSingularSubcomplex J N : SSet) : SSet) _⦋n + 1⦌) :
    ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) * productValue h φ ψ
      (((smoothSingularSubcomplex I M : SSet) ⊗
        (smoothSingularSubcomplex J N : SSet)).δ j z) = 0 := by
  have : IsManifold I 1 M := .of_le one_le_two
  have : IsManifold J 1 N := .of_le one_le_two
  have hf (j : Fin (n + 2)) := productValue_eq h φ ψ z.1 z.2 (SimplexCategory.δ j)
    (SimplexCategory.δ j) (((smoothSingularSubcomplex I M : SSet) ⊗
      (smoothSingularSubcomplex J N : SSet)).δ j z) rfl rfl
  simp only [hf]
  refine (sum_faces_flatWedgeIntegral h (contDiffOn_simplexForm hφ z.1)
    (contDiffOn_simplexForm hψ z.2) id id).trans ?_
  have h₁ : flatWedgeIntegral (by omega : k + 1 + l = n + 1)
      (extDerivWithin (simplexForm φ z.1) (fullSimplex (n + 1))) (simplexForm ψ z.2) id id = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [vertexPullback_id, vertexPullback_id, extDerivWithin_simplexForm hφ z.1 hx, hφ',
      simplexForm_zero]
    simp [ContinuousAlternatingMap.wedge_def]
  have h₂ : flatWedgeIntegral (by omega : k + (l + 1) = n + 1) (simplexForm φ z.1)
      (extDerivWithin (simplexForm ψ z.2) (fullSimplex (n + 1))) id id = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [vertexPullback_id, vertexPullback_id, extDerivWithin_simplexForm hψ z.2 hx, hψ',
      simplexForm_zero]
    simp [ContinuousAlternatingMap.wedge_def]
  rw [h₁, h₂, mul_zero, add_zero]

end ComplexGeometry.Singular
