module

public import ComplexGeometry.LineBundle.Exponential.Class
import ComplexGeometry.LineBundle.Log.LogChern
public import ComplexGeometry.LineBundle.Picard.Chern
import ComplexGeometry.LineBundle.Chern.Comparison

/-!
# Exactness at the Picard group
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PicardGroup

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [T2Space M] [ParacompactSpace M]

theorem chernClass_exponentialClass (x : holomorphicCohomology E M 1) :
    chernClass (exponentialClass x) = 0 := by
  obtain ⟨L, u, hu⟩ := LineCocycle.exists_logAtlas_holomorphicClass x
  rw [← hu, exponentialClass_holomorphicClass, chernClass_picardClass]
  exact L.nonempty_logAtlas_iff_firstChern_eq_zero.mp ⟨u⟩

theorem mem_range_exponentialClass_iff (a : PicardGroup E M) :
    a ∈ Set.range exponentialClass ↔ chernClass a = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact chernClass_exponentialClass x
  · intro ha
    obtain ⟨L, rfl⟩ := exists_presentation a
    have hL : L.firstChern = 0 := by
      simpa only [chernClass_picardClass] using ha
    obtain ⟨u⟩ := L.nonempty_logAtlas_iff_firstChern_eq_zero.mpr hL
    exact ⟨u.holomorphicClass, exponentialClass_holomorphicClass u⟩

end PicardGroup

end ComplexGeometry
