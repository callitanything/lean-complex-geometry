module

public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface
import ComplexGeometry.Manifold.Germ.RegularGerm
import ComplexGeometry.Manifold.Open.OpenInclusion
import ComplexGeometry.Manifold.Submersion.SubmersionChart

/-!
# Characterization by local regular equations

The implicit function theorem straightens a local scalar equation.
Its nonzero locus gives the complementary open set.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {F E M : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    {S : Set M} {x : M}

variable [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (e : E ≃ₗ[ℂ] F × ℂ)

include e

theorem IsRegularEquationAt.slice {f : M → ℂ} (hf : IsRegularEquationAt E S f x)
    (hx : x ∈ S) : IsHolomorphicSliceAt F ℂ E S x := by
  have hz := hf.zero_iff.mpr hx
  obtain ⟨U,hxU,hp,hs⟩ := exists_regular_restriction hf.regular (hf.surjective hz)
  let a : U := ⟨x,hxU⟩
  obtain ⟨C,hC⟩ := exists_submersionChart e hp (x := a) hs hz
  have hi := isLocalDiffeomorph_openVal 𝓘(ℂ,E) U a
  let d := hi.localInverse
  have hdx : x ∈ d.source := hi.localInverse_mem_source
  have he : d x = a := hi.localInverse_left_inv hi.localInverse_mem_target
  have hdC : d x ∈ C.source := he.symm ▸ hC
  have hd := (d.contMDiffOn_toFun.contMDiffAt (d.open_source.mem_nhds hdx)).continuousAt
  refine ⟨d.trans C.coord,⟨hdx,C.subset hdC⟩,?_⟩
  filter_upwards [hf.eq_zero,hd.eventually (C.open_source.mem_nhds hdC),
    d.open_source.mem_nhds hdx] with y hy hcy hdy
  have hv : (d y).val = y := hi.localInverse_right_inv hdy
  have h := C.eq_iff hcy
  change f (d y).val = 0 ↔ (C.coord (d y)).2 = 0 at h
  rw [hv] at h
  exact hy.symm.trans h

theorem isSmoothHypersurface_iff_local_equations :
    IsSmoothHypersurface F E S ↔ ∀ x, ∃ f, IsRegularEquationAt E S f x := by
  constructor
  · intro h x
    obtain ⟨U,f,hx,hf⟩ := h.exists_regular_equation x
    exact ⟨f,hf x hx⟩
  intro h
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),?_⟩
  · intro x hx
    obtain ⟨f,hf⟩ := h x
    have hn : f x ≠ 0 := mt hf.zero_iff.mp hx
    filter_upwards [hf.regular.continuousAt.eventually_ne hn,hf.eq_zero] with y hy he
    exact mt he.mpr hy
  · intro x hx
    obtain ⟨f,hf⟩ := h x
    exact hf.slice e hx

end ComplexGeometry
