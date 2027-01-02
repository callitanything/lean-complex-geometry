module

public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
import ComplexGeometry.Manifold.VectorField.GluingVelocity

/-!
# Change of frames for a line bundle mapping into the tangent bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι) {D : Set X}

/-- Extensions of a bundle homomorphism from a line to the tangent
bundle transform as expected at points of the exceptional set.
The domain frame is the first index of the displayed transition. -/
theorem twisted_chartVelocity_extension_change (hD : Dense D)
    {V : X → E} {a x : X} {F G : X → E} (ha : x ∈ (chartAt E a).source)
    (hax : x ∈ L.domain (L.indexAt a)) (hf : ContinuousAt F x) (hg : ContinuousAt G x)
    (hF : ∀ᶠ y in 𝓝 x, y ∈ D →
      F y = L.factor (L.indexAt x) (L.indexAt y) y • chartVelocity V x y)
    (hG : ∀ᶠ y in 𝓝 x, y ∈ D →
      G y = L.factor (L.indexAt a) (L.indexAt y) y • chartVelocity V a y) :
    L.factor (L.indexAt a) (L.indexAt x) x •
      tangentCoordChange 𝓘(ℂ,E) x a x (F x) = G x := by
  let W (y : X) := L.factor (L.indexAt a) (L.indexAt y) y • V y
  let f := L.factor (L.indexAt a) (L.indexAt x)
  have hn := ((L.domain (L.indexAt a)).isOpen.inter (L.domain (L.indexAt x)).isOpen).mem_nhds
    (show x ∈ _ from ⟨hax,L.mem_domain x⟩)
  have ht : ContinuousAt f x := ((L.regular _ _).contMDiffAt hn).continuousAt
  rw [← map_smul]
  apply chartVelocity_extension_change (V := W) hD ha (ht.smul hf) hg
  · filter_upwards [hF,hn] with y hy hy'
    intro hd
    change L.factor (L.indexAt a) (L.indexAt x) y • F y = chartVelocity W x y
    unfold W
    rw [hy hd,chartVelocity,chartVelocity,map_smul,smul_smul,mul_comm,
      ← L.comp _ _ _ y hy'.1 hy'.2 (L.mem_domain y)]
  · filter_upwards [hG] with y hy
    intro hd
    rw [hy hd,chartVelocity,chartVelocity]
    exact (map_smul _ _ _).symm

end ComplexGeometry.LineCocycle
