module
import ComplexGeometry.Manifold.Germ.FiniteAnalyticChoice
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Algebra.Structures

/-! # Branches of a holomorphic power germ -/

public noncomputable section
open Filter Function Set IsManifold Polynomial
open scoped ContDiff Manifold Topology
namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {x : X} {f g : X → ℂ} {m : ℕ}

/-- Two holomorphic germs with the same positive power differ by a constant root of unity. -/
theorem eventuallyEq_root_mul_of_pow_eq (hm : 0 < m)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (h : ∀ᶠ y in 𝓝 x, f y ^ m = g y ^ m) :
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ f =ᶠ[𝓝 x] (fun y ↦ ζ * g y) := by
  classical
  let R : Set ℂ := {ζ | ζ ^ m = 1}
  have hfinite : R.Finite := (nthRootsFinset m (1 : ℂ)).finite_toSet.subset (by
    intro z hz
    exact (mem_nthRootsFinset hm _).mpr hz)
  let : Finite R := hfinite.to_subtype
  have hchoice : ∀ᶠ y in 𝓝 x, ∃ ζ : R, f y = ζ.val * g y := by
    filter_upwards [h] with y hy
    by_cases hzero : g y = 0
    · have hfzero : f y = 0 := eq_zero_of_pow_eq_zero (by rw [hy,hzero,zero_pow hm.ne'])
      exact ⟨⟨1,by simp [R]⟩, by simp [hfzero,hzero]⟩
    · have hroot : (f y / g y) ^ m = 1 := by rw [div_pow,hy,div_self (pow_ne_zero _ hzero)]
      exact ⟨⟨f y / g y,hroot⟩, (div_mul_cancel₀ (f y) hzero).symm⟩
  obtain ⟨ζ,hζ⟩ := exists_eventuallyEq_of_finite_holomorphic hf
    (fun ζ : R ↦ contMDiffAt_const.mul hg) hchoice
  exact ⟨ζ.val,ζ.property,hζ⟩

/-- Multiples of a nonzero germ agree exactly when their scalars agree. -/
theorem root_multiples_eventuallyEq_iff (a b : ℂ)
    (hg : ¬ ∀ᶠ y in 𝓝 x, g y = 0) :
    (fun y ↦ a * g y) =ᶠ[𝓝 x] (fun y ↦ b * g y) ↔ a = b := by
  constructor
  · intro h
    have hfreq : ∃ᶠ y in 𝓝 x, g y ≠ 0 := not_eventually.mp hg
    obtain ⟨y,hy,he⟩ := (hfreq.and_eventually h).exists
    exact mul_right_cancel₀ hy he
  · rintro rfl
    exact Eventually.of_forall (fun _ ↦ rfl)

end ComplexGeometry
