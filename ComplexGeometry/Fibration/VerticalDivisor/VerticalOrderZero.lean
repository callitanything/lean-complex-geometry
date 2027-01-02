module

public import ComplexGeometry.Fibration.VerticalDivisor.VerticalOrder
import ComplexGeometry.LineBundle.Morphism.DivisibilityOn
import ComplexGeometry.LineBundle.Section.Identity

/-!
# A fiber avoiding the zero set has whole-fiber order zero
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {t : HolomorphicFunction ℂ B} {b : B}
  {r : B → ℕ}

theorem isResidual_of_frame (hu : ∀ x, u.val x ≠ 0) (ht : ∃ x, T x = 0) :
    IsResidual T u := by
  constructor
  · exact ⟨0, dividesSection_of_nowhere_zero hu _⟩
  · intro hh
    obtain ⟨w, hw⟩ := scalarSection_divides_iff.mp hh
    obtain ⟨x, hx⟩ := ht
    have he := congrFun (congrArg Subtype.val hw) x
    simp [hx] at he
    exact hu x he

theorem hasVerticalOrderAt_zero_of_frame (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
    (hc : IsClosedMap p) (hb : b ∈ range p) (hu : ∀ x, p x = b → u.val x ≠ 0) :
    HasVerticalOrderAt hp u b 0 := by
  let Z : Set M := {x | u.val x ≠ 0}ᶜ
  have hZ : IsClosed Z := (L.isOpen_nonzero u).isClosed_compl
  let U : Opens B := ⟨(chartAt ℂ b).source ∩ (p '' Z)ᶜ,
    (chartAt ℂ b).open_source.inter (hc Z hZ).isOpen_compl⟩
  have hbU : b ∈ U := by
    refine ⟨mem_chart_source ℂ b, ?_⟩
    rintro ⟨x, hx, hpx⟩
    exact hx (hu x hpx)
  have hchart : (U : Set B) ⊆ (chartAt ℂ b).source := fun _ hx ↦ hx.1
  obtain ⟨t, ht, htval⟩ := exists_singleParameter_on hbU hchart
  refine ⟨U, hbU, hchart, t, ht, htval, L.toOpen (fiberTube hp.continuous U) u, ?_, ?_⟩
  · simp
  · apply isResidual_of_frame
    · intro x hx
      have hnot := x.property.2
      have hx0 : u.val x.val = 0 := hx
      exact hnot ⟨x.val, (show x.val ∈ Z from by simpa [Z] using hx0), rfl⟩
    · obtain ⟨x, hx⟩ := hb
      have hxu : x ∈ fiberTube hp.continuous U := by
        change p x ∈ U
        rw [hx]
        exact hbU
      refine ⟨⟨x, hxu⟩, ?_⟩
      change t ⟨p x, hxu⟩ = 0
      exact (ht.eq_zero_iff _).mpr (Subtype.ext hx)

end ComplexGeometry.LineCocycle
