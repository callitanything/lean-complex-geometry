module
import ComplexGeometry.Fibration.BaseChange.MatchedLiftCompact
import ComplexGeometry.Fibration.BaseChange.MatchedRegularFiber
public import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLiftGerms
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity

/-! # Homeomorphisms of regular lift fibers -/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open TauCeti.RiemannSurface

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q) (hqsurj : Surjective q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity hp hs b)

include hp hs hq hqclosed hqsurj hf hmatch in
/-- Over multiplicity-one fibers, the lift-value fiber maps homeomorphically to the original fiber. -/
theorem liftValue_fiber_homeomorph (b : B) (hm : fiberMultiplicity hp hs b = 1)
    (d : D) (hqd : q d = b) :
    ∃ e : ↥(holomorphicLiftValue E p q ⁻¹' {d}) ≃ₜ ↥(p ⁻¹' {b}),
      ∀ y, (e y).val = holomorphicLiftBase E p q y.val := by
  let : CompactSpace (HolomorphicLiftSpace E p q) := compactSpace_holomorphicLiftSpace hp hs hq hqclosed hqsurj hf hmatch
  let F : Set (HolomorphicLiftSpace E p q) := holomorphicLiftValue E p q ⁻¹' {d}
  let G : Set X := p ⁻¹' {b}
  have hF : IsClosed F := isClosed_singleton.preimage (continuous_holomorphicLiftValue (E := E) p q)
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let f : F → G := fun y ↦ ⟨holomorphicLiftBase E p q y.val, by
    have hy := holomorphicLiftValue_eq p q y.val
    rw [show holomorphicLiftValue E p q y.val = d from y.property, hqd] at hy
    exact hy.symm⟩
  have hunique (x : X) (hx : p x = b) : ∃! y : HolomorphicLiftSpace E p q,
      holomorphicLiftBase E p q y = x ∧ holomorphicLiftValue E p q y = d := by
    let i : ↥(q ⁻¹' {p x}) := ⟨d, by simpa only [mem_preimage,mem_singleton_iff,hx] using hqd⟩
    exact existsUnique_lift_point_of_multiplicity_one hp hs hq hqclosed hf hmatch x (hx ▸ hm) i
  have hinj : Injective f := by
    intro a c he
    have ha : holomorphicLiftBase E p q a.val = holomorphicLiftBase E p q c.val := congrArg Subtype.val he
    have hxa : p (holomorphicLiftBase E p q a.val) = b := (f a).property
    apply Subtype.ext
    exact (hunique _ hxa).unique ⟨rfl,a.property⟩ ⟨ha.symm,c.property⟩
  have hsurj : Surjective f := by
    intro x
    obtain ⟨y,⟨hy,hv⟩,_⟩ := hunique x.val x.property
    exact ⟨⟨y,hv⟩, Subtype.ext hy⟩
  let E₀ : F ≃ G := Equiv.ofBijective f ⟨hinj,hsurj⟩
  have hcont : Continuous E₀ := by
    exact (continuous_holomorphicLiftBase (E := E) p q).comp continuous_subtypeVal |>.subtype_mk _
  let h : F ≃ₜ G := hcont.homeoOfEquivCompactToT2
  exact ⟨h,fun _ ↦ rfl⟩
end ComplexGeometry
