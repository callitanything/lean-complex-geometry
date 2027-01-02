module

public import ComplexGeometry.Curve.Chart.SingleParameter
import ComplexGeometry.Manifold.Submersion.SubmersionSection
import ComplexGeometry.Analysis.Cauchy.ParameterDivision
import ComplexGeometry.Curve.Germ.CurveDivisibility
import ComplexGeometry.Curve.Germ.CurveFactor

/-!
# Division by the parameter at a regular point

Only the central fiber enters the vanishing condition. A local section
of the projection at each point of that fiber gives the density needed
to glue the quotients.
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

include e hp ht

theorem exists_factor_of_regular_vanishing {x : M}
    (hx : p x = b) (hd : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    {f : M → ℂ} (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f y)
    (hz : ∀ᶠ y in 𝓝 x, p y = b → f y = 0) :
    ∃ g : M → ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g y) ∧
      ∀ᶠ y in 𝓝 x, f y = g y * t (p y) := by
  obtain ⟨C, hxC⟩ := exists_submersionChart e hp hd hx
  let q := C.coord x
  let P := C.coord.invFun
  have hxsource := C.subset hxC
  have hqtarget : q ∈ C.coord.target := C.coord.toOpenPartialHomeomorph.map_source hxsource
  have hPx : P q = x := C.coord.toOpenPartialHomeomorph.left_inv hxsource
  have hPcont : ContinuousAt P q :=
    (C.coord.contMDiffOn_invFun.contMDiffAt (C.coord.open_target.mem_nhds hqtarget)).continuousAt
  have hnear : ∀ᶠ z in 𝓝 q, z ∈ C.coord.target ∧ P z ∈ C.source ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (P z) ∧ (p (P z) = b → f (P z) = 0) := by
    have hS := hPcont.preimage_mem_nhds (by simpa [hPx] using C.open_source.mem_nhds hxC)
    have hF := hPcont.tendsto.eventually (by simpa [hPx] using hf)
    have hZ := hPcont.tendsto.eventually (by simpa [hPx] using hz)
    filter_upwards [C.coord.open_target.mem_nhds hqtarget, hS, hF, hZ] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, hz2, hz3, hz4⟩
  have hfd : ∀ᶠ z in 𝓝 q, ContDiffAt ℂ ∞ (f ∘ P) z := by
    filter_upwards [hnear] with z hz
    exact (hz.2.2.1.comp z (C.coord.contMDiffOn_invFun.contMDiffAt
      (C.coord.open_target.mem_nhds hz.1))).contDiffAt
  have hzero : ∀ᶠ a in 𝓝 q.1, (f ∘ P) (a, q.2) = 0 := by
    have hh : ContinuousAt (fun a : F ↦ (a, q.2)) q.1 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hh.eventually hnear] with a ha
    apply ha.2.2.2
    apply (C.eq_iff ha.2.1).mpr
    have hr := C.coord.toOpenPartialHomeomorph.right_inv ha.1
    change C.coord (P (a, q.2)) = (a, q.2) at hr
    rw [hr]
    exact (C.eq_iff hxC).mp hx
  obtain ⟨k, hk, hfact⟩ := exists_factor_snd hfd hzero
  have hle : curveOrderAt t b ≤ curveOrderAt (curveParameter b) b := by
    rw [ht.simple, curveOrderAt_curveParameter]
  obtain ⟨u, hu, hparam⟩ := (curveOrderAt_le_iff t.contMDiff.contMDiffAt
    (contMDiffAt_curveParameter b)).mp hle
  let g : M → ℂ := fun y ↦ k (C.coord y) * u (p y)
  have hcoordcont := (C.coord.contMDiffOn_toFun.contMDiffAt
    (C.coord.open_source.mem_nhds hxsource)).continuousAt
  have hkn := hcoordcont.eventually hk
  have hfn := hcoordcont.eventually hfact
  have hun := (hp.continuous.continuousAt (x := x)).tendsto.eventually
    (by simpa [hx] using eventually_contMDiffAt_curve hu)
  have hpn := (hp.continuous.continuousAt (x := x)).tendsto.eventually (by simpa [hx] using hparam)
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [C.coord.open_source.mem_nhds hxsource, hkn, hun] with y hy hky huy
    exact (hky.contMDiffAt.comp y (C.coord.contMDiffOn_toFun.contMDiffAt
      (C.coord.open_source.mem_nhds hy))).mul (huy.comp y (hp y))
  · filter_upwards [C.open_source.mem_nhds hxC, hfn, hpn] with y hy hfy hpy
    have hycoord := C.subset hy
    have hl := C.coord.toOpenPartialHomeomorph.left_inv hycoord
    change P (C.coord y) = y at hl
    change f (P (C.coord y)) = k (C.coord y) * ((C.coord y).2 - q.2) at hfy
    rw [hl] at hfy
    have hproj := C.proj y hy
    have hqx : q.2 = chartAt ℂ b b := by
      exact (C.eq_iff hxC).mp hx
    change curveParameter b (p y) = u (p y) * t (p y) at hpy
    have heq : (C.coord y).2 - q.2 = u (p y) * t (p y) := by
      rw [hproj, hqx]
      exact hpy
    rw [heq] at hfy
    simpa [g, mul_assoc] using hfy

theorem dense_ne_zero_of_regular_value
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    Dense {x | t (p x) ≠ 0} := by
  intro x
  by_cases hx : t (p x) ≠ 0
  · exact subset_closure hx
  · have hxb : p x = b := ht.unique _ (not_ne_iff.mp hx)
    obtain ⟨V, σ, hxV, hσ, hsm, hright⟩ :=
      exists_local_section_of_surjective_mfderiv e hp (hd x hxb)
    apply mem_closure_iff_nhds.mpr
    intro U hU
    have hσcont := ((hsm (p x) hxV).contMDiffAt (V.isOpen.mem_nhds hxV)).continuousAt
    have hnear : σ ⁻¹' U ∩ (V : Set B) ∈ 𝓝 (p x) :=
      inter_mem (hσcont.preimage_mem_nhds (by simpa [hσ] using hU))
        (V.isOpen.mem_nhds hxV)
    obtain ⟨z, ⟨hzU, hzV⟩, hzt⟩ := (mem_closure_iff_nhds.mp (ht.dense (p x))) _ hnear
    exact ⟨σ z, hzU, by simpa [hright z hzV] using hzt⟩

end ComplexGeometry
