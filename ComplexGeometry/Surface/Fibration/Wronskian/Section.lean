module

public import ComplexGeometry.Surface.Fibration.Wronskian.Coordinates
public import ComplexGeometry.LineBundle.Section.Differential.BracketLinear

/-!
# The relative Wronskian of two sections on a surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (e : Basis (Fin 2) ℂ E) (s t : L.sections)

theorem relativeWronskian_mem :
    (fun x ↦ planeWedge e (modelDifferential E ℂ p x) (sectionBracket s t x)) ∈
      (L.wronskianLine hp).sections := by
  apply (L.wronskianLine hp).mem_sections_iff_at_index.mpr
  intro a
  have h := (contMDiffAt_curveParameter (p a)).comp a (hp a)
  have hv := contMDiffAt_chartDifferential h
  have hw := contMDiffAt_chartBracket s t a
  apply (((hv (e 0)).mul (hw (e 1))).sub
    ((hv (e 1)).mul (hw (e 0)))).congr_of_eventuallyEq
  filter_upwards [(chartAt E a).open_source.mem_nhds (mem_chart_source E a),
    (L.domain (L.indexAt a)).isOpen.mem_nhds (L.mem_domain a),
    (hp.continuous.tendsto a).eventually
      ((chartAt ℂ (p a)).open_source.eventually_mem (mem_chart_source ℂ (p a)))] with x hx hi hb
  exact wronskianLine_coeff hp e s t hx hi hb

/-- Wedge the base differential in the first position with the alternating
differential of the two sections in the second position. -/
def relativeWronskian : L.sections →ₗ[ℂ] (L.wronskianLine hp).sections where
  toFun t := ⟨_,relativeWronskian_mem hp e s t⟩
  map_add' t u := by
    apply Subtype.ext
    funext x
    simp [sectionBracket_add,planeWedge]
    ring
  map_smul' c t := by
    apply Subtype.ext
    funext x
    simp [sectionBracket_smul,planeWedge]
    ring

theorem relativeWronskian_apply (x : X) :
    (relativeWronskian hp e s t).val x =
      planeWedge e (modelDifferential E ℂ p x) (sectionBracket s t x) := rfl

@[simp] theorem relativeWronskian_self : relativeWronskian hp e s s = 0 := by
  apply Subtype.ext
  funext x
  rw [relativeWronskian_apply]
  simp [sectionBracket,planeWedge]

end ComplexGeometry.LineCocycle
