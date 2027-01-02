module

public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import ComplexGeometry.Manifold.Hermitian.Existence

/-!
# Hermitian metrics and Kähler metrics on complex manifolds

A Hermitian metric on a complex manifold is a smooth Riemannian metric `g` for which multiplication
by `i` is an isometry. Its fundamental form is `ω(v, w) = g(iv, w)`. The metric is Kähler if
`dω = 0`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A Hermitian metric: a smooth Riemannian metric for which multiplication by `i` is an
isometry. -/
structure HermitianMetric extends
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) where
  /-- Multiplication by `i` preserves the inner product. -/
  inner_I (x : M) (v w : E) : inner x (Complex.I • v : E) (Complex.I • w : E) = inner x v w

/-- The smooth Riemannian metric underlying a Hermitian metric. -/
add_decl_doc HermitianMetric.toContMDiffRiemannianMetric

namespace HermitianMetric
variable {E M} [FiniteDimensional ℂ E] (g : HermitianMetric E M)

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

omit [FiniteDimensional ℂ E] in
theorem inner_J (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x (J₀ x v) (J₀ x w) = g.inner x v w := by
  rw [TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply,
    TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply]
  exact g.inner_I x v w

/-- The fundamental form `ω(v, w) = g(iv, w)`. It is the Kähler form of the vendored theory of
almost complex structures, for the inner products of `g`. -/
def fundamentalForm : TauCeti.SmoothForm 𝓘(ℝ, E) M ℝ 2 :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  (J₀).kahlerTwoForm g.inner_J

/-- The value of the fundamental form is `ω(v, w) = g(iv, w)`. -/
theorem fundamentalForm_apply (x : M) (v w : E) :
    g.fundamentalForm.val x ![v, w] = g.inner x (Complex.I • v : E) w := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  refine ((J₀).kahlerTwoForm_apply_two g.inner_J x v w).trans ?_
  rw [TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply]
  rfl

/-- The fundamental form is positive on the pairs `(v, iv)`. -/
theorem fundamentalForm_pos (x : M) {v : E} (hv : v ≠ 0) :
    0 < g.fundamentalForm.val x ![v, (Complex.I • v : E)] := by
  rw [fundamentalForm_apply, g.inner_I]
  exact g.pos x v hv

/-- A Hermitian metric is Kähler if its fundamental form is closed. -/
def IsKahler : Prop := TauCeti.mextDerivₗ 𝓘(ℝ, E) 2 g.fundamentalForm = 0

/-- Every compact Hausdorff complex manifold has a Hermitian metric. -/
theorem nonempty [T2Space M] [CompactSpace M] : Nonempty (HermitianMetric E M) := by
  obtain ⟨g, hg⟩ := SurfaceAnalysis.Hodge.hermitian (E := E) (M := M)
  refine ⟨{ g with inner_I := fun x v w ↦ ?_ }⟩
  have h := hg x v w
  rwa [TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply,
    TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply] at h

end HermitianMetric
end ComplexGeometry
