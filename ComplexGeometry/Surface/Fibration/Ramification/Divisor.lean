module

public import ComplexGeometry.Surface.Fibration.Ramification.Fibre
public import ComplexGeometry.Divisor.Weight.OtherFactors

/-!
# The repeated components over a finite set of fibres
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]

/-- Sum of the repeated parts of the full fibres over the chosen values.
For the critical values this is the divisor used to normalize the differential. -/
abbrev verticalRamificationLine : LineCocycle E X
    (∀ b : S, ↥(divisorComponents (fibreDivisorSection hp b.val)) → X) :=
  weightedTensor (fun b : S ↦ fibreRamificationLine hp hs b.val) (fun _ ↦ 1)

abbrev verticalRamificationSection : (verticalRamificationLine hp hs S).sections :=
  weightedSection (fun b : S ↦ fibreRamificationLine hp hs b.val)
    (fun b ↦ fibreRamificationSection hp hs b.val) (fun _ ↦ 1)

theorem verticalRamificationSection_apply (x : X) :
    (verticalRamificationSection hp hs S).val x =
      ∏ b : S, (fibreRamificationSection hp hs b.val).val x := by
  simp only [verticalRamificationSection, weightedSection_apply, pow_one]

theorem verticalRamificationSection_ne_zero {x : X} (hx : p x ∉ S) :
    (verticalRamificationSection hp hs S).val x ≠ 0 := by
  rw [verticalRamificationSection_apply]
  exact Finset.prod_ne_zero_iff.mpr fun b _ h ↦ hx
    ((fibreRamificationSection_support hp hs b.val x h).symm ▸ b.property)

theorem exists_unit_verticalRamification {x : X} (hx : p x ∈ S) :
    let A := verticalRamificationLine hp hs S
    let R := fibreRamificationLine hp hs (p x)
    ∃ u : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u x ∧ u x ≠ 0 ∧
      ∀ y, A.coeff (verticalRamificationSection hp hs S).val (A.indexAt x) y =
        u y * R.coeff (fibreRamificationSection hp hs (p x)).val (R.indexAt x) y := by
  obtain ⟨u,hu,h₀,he⟩ := exists_unit_weightedSection
    (fun b : S ↦ fibreRamificationLine hp hs b.val)
    (fun b ↦ fibreRamificationSection hp hs b.val) (fun _ ↦ 1)
    (x := x) ⟨p x,hx⟩ (fun b hb _ hz ↦
      hb (Subtype.ext (fibreRamificationSection_support hp hs b.val x hz).symm))
  exact ⟨u,hu,h₀,fun y ↦ by simpa only [pow_one] using he y⟩

end ComplexGeometry
