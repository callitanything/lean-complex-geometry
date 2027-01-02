module

public import ComplexGeometry.Curve.Residue.ScalarForm
import ComplexGeometry.Analysis.Residue.DifferenceResidue
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Basic

/-!
# The residue of the difference in a curve chart
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

namespace LineCocycle

variable {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {x : C} (η : (canonicalLine ℂ C).sections)

variable {ι κ : Type*} {L : LineCocycle ℂ C ι} {K : LineCocycle ℂ C κ}
  {s : L.sections} {t : K.sections} {r q h u : C → ℂ}

/-- Compute the residue using the two denominators in the frames preferred
at this point. They may vanish simultaneously. -/
theorem scalarForm_residue_sub
    (hs : s.val x = 0 → sectionDifferential s x 1 ≠ 0)
    (ht : t.val x = 0 → sectionDifferential t x 1 ≠ 0)
    (hr : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ r x)
    (hq : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ q x)
    (hh : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ h x)
    (hu : ∀ᶠ y in 𝓝 x, L.coeff s.val (L.indexAt x) y ≠ 0 →
      K.coeff t.val (K.indexAt x) y ≠ 0 →
      u y = r y / L.coeff s.val (L.indexAt x) y - q y / K.coeff t.val (K.indexAt x) y - h y) :
    (scalarForm η u).residue x =
      (if s.val x = 0 then η.val x * r x / sectionDifferential s x 1 else 0) -
      (if t.val x = 0 then η.val x * q x / sectionDifferential t x 1 else 0) := by
  have hm := (chartAt ℂ x).continuousAt_symm
    ((chartAt ℂ x).map_source (mem_chart_source ℂ x)) |>.tendsto
  rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at hm
  have ha (f : C → ℂ) (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f x) :
      AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    (analyticAt_symm_curveChart_iff x (mem_chart_source ℂ x)).mpr hf
  have he := residue_of_sub_quotients (u := (scalarForm η u).coeff (chartAt ℂ x))
    (analyticAt_sectionChart η x) (ha r hr) (ha q hq) (ha h hh)
    (analyticAt_sectionChart s x) (analyticAt_sectionChart t x)
    (by rwa [sectionChart_center,deriv_sectionChart])
    (by rwa [sectionChart_center,deriv_sectionChart]) (by
      filter_upwards [scalarForm_coeff η u x,hm.eventually hu] with z hz he
      intro hd he'
      exact hz.trans (congrArg (sectionChart η x z * ·) (he hd he')))
  rw [OneForm.residue_def]
  simpa only [sectionChart_center,deriv_sectionChart,comp_apply,
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using he

end LineCocycle

end ComplexGeometry
