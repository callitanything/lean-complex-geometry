module

public import ComplexGeometry.Manifold.OneForm.Holomorphic.Coordinates
import ComplexGeometry.Manifold.Germ.GermPersistence
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms

/-!
# Unique continuation for a holomorphic one-form
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicOneForms

open Module holomorphicGerms

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {α : holomorphicOneForms E X} {x : X}

/-- A nonzero germ of a form has a nonzero coefficient germ. The
coefficient can vanish at the center. -/
theorem exists_nonzero_coeff_of_germ (h : ¬ α.val =ᶠ[𝓝 x] 0) :
    ∃ v : E, ofFun (contMDiffAt_apply α (mem_chart_source E x) v) ≠ 0 := by
  by_contra! hn
  let e := finBasis ℂ E
  have h₁ (i : Fin (finrank ℂ E)) :
      ∀ᶠ y in 𝓝 x, chartCovector α.val x y (e i) = 0 :=
    (ofFun_eq_zero_iff _).mp (hn (e i))
  apply h
  filter_upwards [Filter.eventually_all.mpr h₁,
    (chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy hy'
  apply (chartCovector_eq_zero_iff α.val hy').mp
  have he : (chartCovector α.val x y).toLinearMap = 0 := e.ext hy
  exact ContinuousLinearMap.ext fun w ↦ DFunLike.congr_fun he w

theorem isClopen_zero_germs (α : holomorphicOneForms E X) :
    IsClopen {x | α.val =ᶠ[𝓝 x] 0} := by
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨v,hv⟩ := exists_nonzero_coeff_of_germ (x := x) (α := α) hx
    filter_upwards [eventually_ne_zero_ofFun _ hv] with y hy
    obtain ⟨hf,hn⟩ := hy
    intro he
    apply hn
    apply (ofFun_eq_zero_iff hf).mpr
    change α.val =ᶠ[𝓝 y] 0 at he
    filter_upwards [he] with z hz
    simp [chartCovector,hz]
  · exact isOpen_iff_mem_nhds.mpr fun _ hx ↦ eventually_eventually_nhds.mpr hx

variable [PreconnectedSpace X]

theorem eq_zero_of_eventuallyEq (h : α.val =ᶠ[𝓝 x] 0) : α = 0 := by
  have he := (isClopen_zero_germs α).eq_univ ⟨x,h⟩
  apply Subtype.ext
  funext y
  exact EventuallyEq.eq_of_nhds (eq_univ_iff_forall.mp he y)

theorem exists_nonzero_coeff (h : α ≠ 0) (x : X) :
    ∃ v : E, ofFun (contMDiffAt_apply α (mem_chart_source E x) v) ≠ 0 :=
  exists_nonzero_coeff_of_germ fun he ↦ h (eq_zero_of_eventuallyEq he)

theorem dense_nonzero (h : α ≠ 0) : Dense {x | α.val x ≠ 0} := by
  intro x
  rw [mem_closure_iff_frequently]
  intro hz
  apply h
  apply eq_zero_of_eventuallyEq (x := x)
  filter_upwards [hz] with y hy
  exact not_not.mp hy

end ComplexGeometry.holomorphicOneForms
