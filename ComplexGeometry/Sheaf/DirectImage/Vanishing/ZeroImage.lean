module

import ComplexGeometry.Sheaf.DirectImage.Vanishing.AcyclicDirectImage
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.Cohomology.Basic

/-!
# Vanishing of cohomology when all direct images vanish
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {X Y : Type} [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y]
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

theorem subsingleton_moduleCohomology_of_isZero (h : IsZero A) (q : ℕ) :
    Subsingleton (moduleCohomology A q) := by
  have hz (x : moduleCohomology A q) : x = 0 := by
    have he := DFunLike.congr_fun (moduleCohomologyMap_add q (𝟙 A) (𝟙 A)) x
    rw [h.eq_of_src (𝟙 A + 𝟙 A) (𝟙 A),LinearMap.add_apply,moduleCohomologyMap_id] at he
    exact add_left_cancel (show x + x = x + 0 by rw [add_zero]; exact he.symm)
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

theorem subsingleton_moduleCohomology_of_zero_images {p : X → Y}
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    (hz : ∀ n, IsZero (higherDirectImage hp A n)) (q : ℕ) :
    Subsingleton (moduleCohomology A q) := by
  have := subsingleton_moduleCohomology_of_isZero (hz 0) q
  let e := (acyclicDirectImageEquiv hp A (fun n ↦ hz (n+1)) q).trans
    (moduleCohomologyEquiv q (higherDirectImageZeroIso hp A).symm)
  exact e.injective.subsingleton

end ComplexGeometry
