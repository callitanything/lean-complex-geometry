module

public import ComplexGeometry.AnalyticSet.Equation.RegularEquation
import ComplexGeometry.Curve.Map.CurveRamification
public import ComplexGeometry.Curve.Germ.CurveOrder
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Comparing two local equations at a point of intersection

Retract onto the second curve in a common parameter. Subtracting a
function composed with the retraction gives a multiple of the second
curve's equation. Restriction to the first curve compares the orders.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E B C M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {i : B → M} {j : C → M} {b : B} {c : C}

omit [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ) ∞ C] in
theorem exists_local_curve_retraction (hej : Topology.IsEmbedding j) (he : i b = j c)
    {p : M → ℂ} (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ p (i b))
    (hpi : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ (p ∘ i) b)
    (hpj : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ (p ∘ j) c) :
    ∃ r : M → C, r (i b) = c ∧ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ r (i b) ∧
      IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ (r ∘ i) b ∧
      ∀ᶠ y in 𝓝 (i b), y ∈ range j → j (r y) = y := by
  let r := hpj.localInverse ∘ p
  have hd : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ hpj.localInverse (p (i b)) := by
    rw [he]
    exact hpj.localInverse_isLocalDiffeomorphAt
  refine ⟨r,?_,hd.contMDiffAt.comp _ hp,hpi.comp 𝓘(ℂ) C hd,?_⟩
  · rw [he]
    exact hpj.localInverse_left_inv hpj.localInverse_mem_target
  · have h : ∀ᶠ z in 𝓝 c, r (j z) = z := hpj.localInverse_eventuallyEq_left
    rw [hej.isInducing.nhds_eq_comap,eventually_comap] at h
    rw [he]
    filter_upwards [h] with y hy
    rintro ⟨z,rfl⟩
    rw [hy z rfl]

variable [FiniteDimensional ℂ E]
theorem curveOrderAt_le_of_retraction {f g : M → ℂ}
    (hi : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ i b)
    (hj : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ j c)
    (he : i b = j c) (hf : IsRegularEquationAt E (range j) f (i b))
    (hg : IsRegularEquationAt E (range i) g (j c))
    {r : M → C} (hr : r (i b) = c) (hdr : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ r (i b))
    (hq : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ (r ∘ i) b)
    (hret : ∀ᶠ y in 𝓝 (i b), y ∈ range j → j (r y) = y) :
    curveOrderAt (f ∘ i) b ≤ curveOrderAt (g ∘ j) c := by
  have h₁ := hg.regular.comp c hj
  have h₂ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (g ∘ j) (r (i b)) := hr.symm ▸ h₁
  have h₃ : IsRegularEquationAt E (range i) g (i b) := he.symm ▸ hg
  have hdiff : ∀ᶠ y in 𝓝 (i b), y ∈ range j → (g ∘ j) (r y) - g y = 0 := by
    filter_upwards [hret] with y hy h
    exact sub_eq_zero.mpr (congrArg g (hy h))
  obtain ⟨k,hk,hke⟩ := hf.divides ((h₂.comp _ hdr).sub h₃.regular) hdiff
  have hki : (g ∘ j) ∘ (r ∘ i) =ᶠ[𝓝 b] (fun z ↦ (k ∘ i) z * (f ∘ i) z) := by
    filter_upwards [hi.continuousAt.eventually hke,hi.continuousAt.eventually h₃.eq_zero]
      with z hz hgz
    have hgz' := hgz.mpr (mem_range_self z)
    simpa only [Function.comp_apply,hgz',sub_zero] using hz
  have hh := curveOrderAt_congr hki
  have hram := ramificationIndexAt_eq_one_of_leftInverse hq.contMDiffAt
    hq.contMDiffAt_localInverse hq.localInverse_eventuallyEq_left
  rw [curveOrderAt_comp (p := r ∘ i) (b := b) h₂ hq.contMDiffAt,hram,mul_one,
    curveOrderAt_mul (hk.comp b hi) (hf.regular.comp b hi)] at hh
  change curveOrderAt (g ∘ j) (r (i b)) = _ at hh
  rw [hr] at hh
  exact le_trans (le_add_self) hh.ge

end ComplexGeometry
