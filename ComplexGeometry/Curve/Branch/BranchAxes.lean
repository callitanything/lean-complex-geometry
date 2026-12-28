module

public import ComplexGeometry.Curve.Branch.BranchPair
public import ComplexGeometry.Surface.Normalization.Branch.DoubleBranches
public import ComplexGeometry.AnalyticSet.Meridian.Local.TransverseParameter

/-!
# The two axes in branch coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]
  {i : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) {x : X}
  {b c : B} {f g : X → ℂ}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

namespace IsBranchCoordinate

variable (hf : IsBranchCoordinate x b c f hi) (hg : IsBranchCoordinate x c b g hi)
  (d : finrank ℂ E = 2)

include hf hg d

theorem axis_subset : ∀ᶠ y in 𝓝 x, g y = 0 → y ∈ range i := by
  let p : X → ℂ × ℂ := fun y ↦ (f y,g y)
  have hp := hf.localDiffeomorph hi hg d
  let U := hp.localInverse.target
  have hu : U ∈ 𝓝 x := hp.localInverse.open_target.mem_nhds hp.localInverse_mem_target
  obtain ⟨j,hj,hj',he⟩ := exists_curveParameter_inverse b
  have ht : Tendsto j (𝓝 0) (𝓝 b) := hj ▸ hj'.continuousAt
  have ht' : Tendsto f (𝓝 x) (𝓝 0) := hf.2.2.2.1 ▸ hf.2.2.1.continuousAt
  have hi' : Tendsto i (𝓝 b) (𝓝 x) := hf.1 ▸ (hi b).continuousAt
  have hs : ∀ᶠ z in 𝓝 b, i z ∈ U ∧ f (i z) = curveParameter b z ∧ g (i z) = 0 :=
    (show ∀ᶠ z in 𝓝 b, i z ∈ U from hi' hu).and (hf.2.2.2.2.1.and hg.2.2.2.2.2)
  filter_upwards [hu,ht'.eventually (he.and (ht.eventually hs))] with y hy ha hz
  rcases ha with ⟨ha,hm,hf',hg'⟩
  have hpy : p (i (j (f y))) = p y := Prod.ext (hf'.trans ha) (hg'.trans hz.symm)
  exact ⟨j (f y),(hp.localInverse_left_inv hm).symm.trans
    ((congrArg hp.localInverse hpy).trans (hp.localInverse_left_inv hy))⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ B] d in
theorem product_zero (hcl : IsClosedMap i) (hp : i ⁻¹' {x} = {b,c}) :
    ∀ᶠ y in 𝓝 x, y ∈ range i → (f * g) y = 0 := by
  have hv : ∀ a ∈ i ⁻¹' {x}, ∀ᶠ z in 𝓝 a, (f * g) (i z) = 0 := by
    rw [hp]
    rintro a (rfl | ha)
    · exact hg.2.2.2.2.2.mono fun z hz ↦ mul_eq_zero_of_right _ hz
    · have : a = c := ha
      subst a
      exact hf.2.2.2.2.2.mono fun z hz ↦ mul_eq_zero_of_left hz _
  filter_upwards [hcl.eventually_nhds_fiber x hv] with y hy
  rintro ⟨a,rfl⟩
  exact hy a rfl

theorem axes (hcl : IsClosedMap i) (hp : i ⁻¹' {x} = {b,c}) :
    ∀ᶠ y in 𝓝 x, y ∈ range i ↔ f y = 0 ∨ g y = 0 := by
  filter_upwards [hf.product_zero hi hg hcl hp,hf.axis_subset hi hg d,hg.axis_subset hi hf d]
    with y hu hv hw
  exact ⟨fun hm ↦ mul_eq_zero.mp (hu hm),Or.rec hw hv⟩

end IsBranchCoordinate

end ComplexGeometry
