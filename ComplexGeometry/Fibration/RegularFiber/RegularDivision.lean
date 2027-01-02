module

public import ComplexGeometry.LineBundle.Section.ScalarSection
import ComplexGeometry.Fibration.RegularFiber.RegularVanishing
public import ComplexGeometry.Curve.Chart.SingleParameter
import ComplexGeometry.Divisor.Equation.LocalDivisibility

/-!
# The ideal of a regular fiber

Division on the whole tube is equivalent to vanishing on the fiber.
The quotient remains a section of the original line bundle.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B M E F : Type*}
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {b : B} {t : HolomorphicFunction ℂ B} (ht : IsSingleParameter t b)

namespace LineCocycle

variable {ι : Type*} {L : LineCocycle E M ι}
  (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

include e ht hd

theorem divides_iff_vanish_on_regular_fiber (s : L.sections) :
    DividesSection (scalarSection (holomorphicPullback hp t)) s ↔
      ∀ x, p x = b → s.val x = 0 := by
  let T := holomorphicPullback hp t
  constructor
  · intro h x hx
    obtain ⟨u, hu⟩ := scalarSection_divides_iff.mp h
    rw [hu, sections_smul_apply]
    change t (p x) * u.val x = 0
    rw [(ht.eq_zero_iff _).mpr hx, zero_mul]
  · intro h
    change DividesSection (scalarSection T) s
    apply dividesSection_of_local (dense_ne_zero_of_regular_value e hp ht hd)
    intro x
    let i := L.indexAt x
    let f := L.coeff s.val i
    have hdom : ∀ᶠ y in 𝓝 x, y ∈ L.domain i :=
      (L.domain i).isOpen.mem_nhds (L.mem_domain x)
    have hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f y := by
      filter_upwards [hdom] with y hy
      exact ((L.mem_sections_iff.mp s.property) i y hy).contMDiffAt ((L.domain i).isOpen.mem_nhds hy)
    have hc (y : M) : (trivial E M).coeff (scalarSection T).val ((trivial E M).indexAt x) y =
        T y := by simp [coeff, trivial, scalarSection]
    simp only [hc]
    by_cases hx : p x = b
    · apply exists_factor_of_regular_vanishing e hp ht hx (hd x hx) hf
      filter_upwards [hdom] with y hy he
      exact (L.coeff_eq_zero_iff s.val hy).mpr (h y he)
    · have hn := (T.contMDiff x).continuousAt.eventually_ne
        (show T x ≠ 0 from fun he ↦ hx (ht.unique _ he))
      refine ⟨fun y ↦ f y / T y, ?_, ?_⟩
      · filter_upwards [hf, hn] with y hy hy'
        exact hy.div₀ (T.contMDiff y) hy'
      · filter_upwards [hn] with y hy
        exact (div_mul_cancel₀ _ hy).symm

theorem existsUnique_div_of_vanish_on_regular_fiber (s : L.sections)
    (hz : ∀ x, p x = b → s.val x = 0) :
    ∃! u : L.sections, s = holomorphicPullback hp t • u := by
  obtain ⟨u, hu⟩ := scalarSection_divides_iff.mp
    ((divides_iff_vanish_on_regular_fiber e hp ht hd s).mpr hz)
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  exact smul_injective_of_dense (T := holomorphicPullback hp t)
    (dense_ne_zero_of_regular_value e hp ht hd) (hv.symm.trans hu)

end LineCocycle

end ComplexGeometry
