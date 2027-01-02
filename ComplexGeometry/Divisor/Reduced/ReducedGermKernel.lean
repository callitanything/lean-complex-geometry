module

public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Fibration.RegularFiber.FiberPullback
public import ComplexGeometry.LineBundle.Stalk.LineStalk
public import ComplexGeometry.LineBundle.Section.OnSubset.RestrictionGerm

/-!
# Kernel of pullback of germs to a reduced image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

open holomorphicGerms

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {s : L.sections}
  (K : LineCocycle E M κ)

theorem fiberPullback_sectionGerm (hs : ∀ b, s.val (i b) = 0) (x : M) :
    fiberPullback hi x (sectionGerm s x) = 0 := by
  funext a
  rcases a with ⟨z,hz⟩
  change i z = x at hz
  subst x
  change holomorphicGerms.pullback (hi z) (sectionGerm s (i z)) = 0
  rw [sectionGerm,pullback_ofFun]
  apply (ofFun_eq_iff _ (contMDiffAt_const (c := (0 : ℂ)))).mpr
  filter_upwards [(hi z).continuousAt.eventually
    ((L.domain _).isOpen.mem_nhds (L.mem_domain (i z)))] with y hy
  exact (L.coeff_eq_zero_iff s.val hy).mpr (hs y)

theorem IsReducedSection.fiberPullback_eq_zero_iff (hr : L.IsReducedSection s (range i))
    (hc : IsClosedMap i) (u : holomorphicGerms E x) :
    fiberPullback hi x u = 0 ↔ sectionGerm s x ∣ u := by
  constructor
  · obtain ⟨f,hf,rfl⟩ := exists_rep u
    intro h
    have hz : ∀ a ∈ i ⁻¹' {x}, ∀ᶠ c in 𝓝 a, f (i c) = 0 := by
      intro a ha
      change i a = x at ha
      subst x
      have he : holomorphicGerms.pullback (hi a) (ofFun hf) = 0 :=
        congrFun h (⟨a,rfl⟩ : ↥(i ⁻¹' {i a}))
      rw [pullback_ofFun] at he
      exact (ofFun_eq_iff (hf.comp a (hi a)) (contMDiffAt_const (c := (0 : ℂ)))).mp he
    have hn := hc.eventually_nhds_fiber x hz
    obtain ⟨g,hg,hfg⟩ := (hr (L.indexAt x) x (L.mem_domain x)).divides _ hf (by
      filter_upwards [hn] with y hy
      rintro ⟨c,rfl⟩
      exact hy c rfl)
    exact ⟨ofFun hg,(ofFun_eq_iff hf ((L.mem_sections_iff_at_index.mp s.property x).mul hg)).mpr hfg⟩
  · rintro ⟨v,rfl⟩
    rw [map_mul,fiberPullback_sectionGerm hi (fun b ↦ (hr.eq_zero_iff _).mpr (mem_range_self b)),
      zero_mul]

end LineCocycle

end ComplexGeometry
