module

public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.LineBundle.Sheaf.Module

/-!
# The coefficient of a section in the tautological root frame
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle.Root

variable {E : Type*} {M ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {n : ℕ} {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (v : L.sections)

/-- The pullback of a section in the tautological frame of the root cover. -/
def sectionRatio (r : L.Root s hn hs) : ℂ :=
  v.val r.base / r.value

theorem sectionRatio_pow (r : L.Root s hn hs) :
    sectionRatio v r ^ n = v.val r.base ^ n / s.val r.base := by
  rw [sectionRatio, div_pow, r.equation]

theorem sectionRatio_eq_zero_iff (r : L.Root s hn hs) :
    sectionRatio v r = 0 ↔ v.val r.base = 0 := by
  simp [sectionRatio, div_eq_zero_iff, r.value_ne_zero]

theorem contMDiff_sectionRatio [IsManifold 𝓘(ℂ, E) ∞ M] :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (sectionRatio (s := s) (hn := hn) (hs := hs) v) := by
  let hb := (isLocalDiffeomorph_base (s := s) (hn := hn) (hs := hs)).contMDiff
  exact (L.pullback hb).contMDiff_div tautological value_ne_zero (L.pullbackSections hb v)

end LineCocycle.Root

end ComplexGeometry
