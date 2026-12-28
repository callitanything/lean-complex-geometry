module

public import ComplexGeometry.Manifold.Open.OpenScalarDescent
public import ComplexGeometry.Topology.Covering.Quotient.QuotientCoordinate

/-!
# Holomorphic changes of quotient coordinates, including over critical values
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X Q : Type*} [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Q]

/-- A chart on a topological quotient whose composite with the quotient
projection is holomorphic and open on the full inverse image. -/
def IsCurveQuotientChart (q : X → Q) (a : OpenPartialHomeomorph Q ℂ) : Prop :=
  ∃ U : Opens X, q ⁻¹' a.source = (U : Set X) ∧
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun u : U ↦ a (q u.val)) ∧
    IsOpenMap (fun u : U ↦ a (q u.val))

variable {E} {q : X → Q} {a b : OpenPartialHomeomorph Q ℂ}

namespace IsCurveQuotientChart

theorem contMDiffAt (ha : IsCurveQuotientChart E q a) {x : X} (hx : q x ∈ a.source) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (a ∘ q) x := by
  obtain ⟨U,hU,h,_⟩ := ha
  let y : U := ⟨x,hU.subset hx⟩
  exact (contMDiffAt_subtype_iff (x := y) (f := a ∘ q)).mp (h y)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,E) ∞ X]
  [SecondCountableTopology X] (d : E ≃ₗ[ℂ] D × ℂ) (hs : Surjective q)

include d hs in
theorem contDiffOn_transition (ha : IsCurveQuotientChart E q a)
    (hb : IsCurveQuotientChart E q b) :
    ContDiffOn ℂ ∞ (a.symm.trans b) (a.symm.trans b).source := by
  obtain ⟨U,hU,h,hopen⟩ := ha
  let f := fun u : U ↦ a (q u.val)
  have ha (u : U) : q u.val ∈ a.source := hU.symm.subset u.property
  apply contDiffOn_of_comp_open_scalar d h hopen (a.symm.trans b).open_source
  · intro z hz
    obtain ⟨x,hx⟩ := hs (a.symm z)
    have hx' : x ∈ U := hU.subset (show q x ∈ a.source by rw [hx]; exact a.map_target hz.1)
    exact ⟨⟨x,hx'⟩,(congrArg a hx).trans (a.right_inv hz.1)⟩
  · change ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (⇑(a.symm.trans b) ∘ f)
      (f ⁻¹' (a.symm.trans b).source)
    have he : ⇑(a.symm.trans b) ∘ f = (b ∘ q) ∘ (Subtype.val : U → X) := by
      funext u
      exact congrArg b (a.left_inv (ha u))
    rw [he]
    intro u hu
    have hu' : a.symm (a (q u.val)) ∈ b.source := hu.2
    rw [a.left_inv (ha u)] at hu'
    exact (contMDiffAt_subtype_iff.mpr (hb.contMDiffAt hu')).contMDiffWithinAt

end IsCurveQuotientChart

end ComplexGeometry
