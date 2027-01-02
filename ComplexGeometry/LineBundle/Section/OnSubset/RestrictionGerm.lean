module

public import ComplexGeometry.Algebra.LocalRing.QuotientRestriction
import ComplexGeometry.Manifold.Immersion.ImmersionRetraction
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Manifold.Germ.GermPullback
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra

/-!
# The local intersection algebra along a smooth hypersurface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B}
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

namespace holomorphicGerms

theorem surjective_pullback_of_injective_mfderiv
    (hd : Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b)) :
    Surjective (pullback (hi b)) := by
  intro u
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  obtain ⟨r,hr,hrd,hri⟩ := exists_local_leftInverse_of_injective_mfderiv hi hd
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f ∘ r) (i b) :=
    (show ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞ f (r (i b)) from hr.symm ▸ hf).comp _ hrd
  refine ⟨ofFun hc,?_⟩
  rw [pullback_ofFun,ofFun_eq_iff]
  filter_upwards [hri] with z hz
  exact congrArg f hz

end holomorphicGerms

open holomorphicGerms

namespace LineCocycle.IsDefiningSection

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} (hs : IsDefiningSection s (range i))
  (e : E ≃ₗ[ℂ] F × ℂ) (he : Topology.IsEmbedding i)

omit [IsManifold 𝓘(ℂ,F) ∞ B] [FiniteDimensional ℂ F] in
include hs he in
theorem pullback_eq_zero_iff (u : holomorphicGerms E (i b)) :
    holomorphicGerms.pullback (hi b) u = 0 ↔ sectionGerm s (i b) ∣ u := by
  have hz : holomorphicGerms.pullback (hi b) (sectionGerm s (i b)) = 0 := by
    rw [sectionGerm,pullback_ofFun]
    apply (ofFun_eq_iff _ (contMDiffAt_const (c := (0 : ℂ)))).mpr
    filter_upwards [(hi b).continuousAt.eventually
      ((L.domain _).isOpen.mem_nhds (L.mem_domain (i b)))] with z hz
    exact (L.coeff_eq_zero_iff s.val hz).mpr ((hs.zero_iff _).mpr (mem_range_self z))
  refine ⟨?_,fun h ↦ by obtain ⟨v,rfl⟩ := h; rw [map_mul,hz,zero_mul]⟩
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  intro h
  rw [pullback_ofFun] at h
  have hh : ∀ᶠ z in 𝓝 b, f (i z) = 0 :=
    (ofFun_eq_iff (hf.comp b (hi b)) (contMDiffAt_const (c := (0 : ℂ)))).mp h
  rw [he.isInducing.nhds_eq_comap,eventually_comap] at hh
  obtain ⟨g,hg,hfg⟩ := (hs.equation (L.mem_domain (i b))).divides hf (by
    filter_upwards [hh] with y hy
    rintro ⟨z,rfl⟩
    exact hy z rfl)
  refine ⟨ofFun hg,?_⟩
  rw [mul_comm]
  exact (ofFun_eq_iff hf (hg.mul (L.mem_sections_iff_at_index.mp s.property (i b)))).mpr hfg

/-- Restriction to the hypersurface turns the two equations into the single
equation obtained by pulling back the second section. -/
def intersectionRestrictionEquiv
    (hd : Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b)) (t : K.sections) :
    IntersectionAlgebra s t (i b) ≃ₐ[ℂ]
      ↥(holomorphicGerms F b) ⧸ Ideal.span {sectionGerm (K.pullbackSections hi t) b} :=
  quotientRestriction (surjective_pullback_of_injective_mfderiv hi hd)
    (hs.pullback_eq_zero_iff hi he) (sectionGerm t (i b))

end LineCocycle.IsDefiningSection

end ComplexGeometry
