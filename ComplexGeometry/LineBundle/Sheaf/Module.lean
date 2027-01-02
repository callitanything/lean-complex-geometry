module

public import ComplexGeometry.LineBundle.Basic
public import Mathlib.Algebra.Module.MinimalAxioms
public import ComplexGeometry.Manifold.Function.Basic

/-!
# The module of sections of a holomorphic line bundle

Multiplication by a nowhere vanishing section identifies the module with
the holomorphic functions. Division is regular because the multipliers
of the two coefficients cancel in each fixed frame.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι)

theorem smul_mem_sections (g : HolomorphicFunction E M)
    (s : L.sections) :
    (fun x ↦ g x * s.val x) ∈ L.sections := by
  rw [L.mem_sections_iff]
  intro i
  have he : L.coeff (fun x ↦ g x * s.val x) i = fun x ↦ g x * L.coeff s.val i x := by
    funext x
    simp [LineCocycle.coeff, mul_left_comm]
  rw [he]
  exact g.contMDiff.contMDiffOn.mul ((L.mem_sections_iff.mp s.property) i)

instance sectionsSMul :
    SMul (HolomorphicFunction E M) L.sections :=
  ⟨fun g s ↦ ⟨_, L.smul_mem_sections g s⟩⟩

@[simp]
theorem sections_smul_apply (g : HolomorphicFunction E M)
    (s : L.sections) (x : M) : (g • s).val x = g x * s.val x := by
  rfl

instance sectionsModule :
    Module (HolomorphicFunction E M) L.sections := by
  apply Module.ofMinimalAxioms
  · intro g s t
    apply Subtype.ext
    funext x
    change g x * (s.val x + t.val x) = g x * s.val x + g x * t.val x
    ring
  · intro g h s
    apply Subtype.ext
    funext x
    change (g x + h x) * s.val x = g x * s.val x + h x * s.val x
    ring
  · intro g h s
    apply Subtype.ext
    funext x
    change (g x * h x) * s.val x = g x * (h x * s.val x)
    ring
  · intro s
    apply Subtype.ext
    funext x
    change 1 * s.val x = s.val x
    simp

instance sectionsTower :
    IsScalarTower ℂ (HolomorphicFunction E M) L.sections := by
  constructor
  intro c g s
  apply Subtype.ext
  funext x
  change (c * g x) * s.val x = c * (g x * s.val x)
  ring

theorem contMDiff_div (t : L.sections) (ht : ∀ x, t.val x ≠ 0)
    (s : L.sections) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x ↦ s.val x / t.val x) := by
  intro x
  let i := L.indexAt x
  have hx : x ∈ L.domain i := L.mem_domain x
  have hsn := ((L.mem_sections_iff.mp s.property) i x hx).contMDiffAt
    ((L.domain i).isOpen.mem_nhds hx)
  have htn := ((L.mem_sections_iff.mp t.property) i x hx).contMDiffAt
    ((L.domain i).isOpen.mem_nhds hx)
  have ht' : L.coeff t.val i x ≠ 0 := by
    intro hz
    exact ht x ((L.coeff_eq_zero_iff t.val hx).mp hz)
  apply (hsn.div₀ htn ht').congr_of_eventuallyEq
  filter_upwards [(L.domain i).isOpen.mem_nhds hx] with y hy
  have hf := L.factor_ne_zero (L.mem_domain y) hy
  change s.val y / t.val y = (L.factor (L.indexAt y) i y * s.val y) /
    (L.factor (L.indexAt y) i y * t.val y)
  exact (mul_div_mul_left _ _ hf).symm

/-- Multiplication by a frame with inverse given by division in the same degree. -/
def frameEquiv (t : L.sections) (ht : ∀ x, t.val x ≠ 0) :
    HolomorphicFunction E M ≃ₗ[HolomorphicFunction E M] L.sections where
  toFun g := g • t
  invFun s := ⟨fun x ↦ s.val x / t.val x, L.contMDiff_div t ht s⟩
  left_inv := by
    intro g
    ext x
    change (g x * t.val x) / t.val x = g x
    exact mul_div_cancel_right₀ _ (ht x)
  right_inv := by
    intro s
    apply Subtype.ext
    funext x
    change s.val x / t.val x * t.val x = s.val x
    exact div_mul_cancel₀ _ (ht x)
  map_add' := by
    intro a b
    apply Subtype.ext
    funext x
    change (a x + b x) * t.val x = a x * t.val x + b x * t.val x
    ring
  map_smul' := by
    intro a b
    apply Subtype.ext
    funext x
    change (a x * b x) * t.val x = a x * (b x * t.val x)
    ring

variable (t : L.sections) (ht : ∀ x, t.val x ≠ 0)

@[simp]
theorem frameEquiv_apply (f : HolomorphicFunction E M) :
    L.frameEquiv t ht f = f • t := by
  rfl

@[simp]
theorem frameEquiv_symm_apply (s : L.sections) (x : M) :
    (L.frameEquiv t ht).symm s x = s.val x / t.val x := by
  rfl

/-- The change of frame is a unit, with no assumption on connectedness. -/
theorem frameEquiv_isUnit_iff (s : L.sections) :
    IsUnit ((L.frameEquiv t ht).symm s) ↔ ∀ x, s.val x ≠ 0 := by
  rw [isUnit_holomorphicFunction_iff]
  simp only [frameEquiv_symm_apply, div_ne_zero_iff]
  exact forall_congr' (fun x ↦ and_iff_left (ht x))

end ComplexGeometry.LineCocycle
