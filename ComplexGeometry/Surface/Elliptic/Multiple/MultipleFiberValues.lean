module

public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues

/-!
# Finiteness of the multiple fibers and their weighted sum
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)

/-- Values with a nontrivial common factor in their fiber multiplicities. -/
def multipleFiberValues : Set B := {b | 1 < fiberMultiplicity hp hs b}

theorem multipleFiberValues_subset_criticalValues :
    multipleFiberValues hp hs ⊆ p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)} := by
  intro b hb
  by_contra hn
  have hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
    fun x hx ↦ Classical.byContradiction fun he ↦ hn ⟨x,he,hx⟩
  obtain ⟨x,hx⟩ := hs b
  have hpos := LinearMap.finrank_le_finrank_of_surjective
    (show Surjective (modelDifferential E ℂ p x) from hd x hx)
  rw [Module.finrank_self] at hpos
  let e : E ≃ₗ[ℂ] (Fin (finrank ℂ E - 1) → ℂ) × ℂ :=
    LinearEquiv.ofFinrankEq _ _ (by
      simp only [finrank_prod,finrank_pi,Fintype.card_fin,Module.finrank_self]
      omega)
  exact (show 1 < fiberMultiplicity hp hs b from hb).ne'
    (fiberMultiplicity_regular hp hs e b hd)

theorem finite_multipleFiberValues : (multipleFiberValues hp hs).Finite := by
  let : CompactSpace B := hs.compactSpace hp.continuous
  exact (finite_criticalValues_curve hp hp.continuous.isClosedMap).subset
    (multipleFiberValues_subset_criticalValues hp hs)

/-- Coefficient of a primitive fiber in the canonical bundle formula. -/
def multipleFiberWeight (b : ↥(multipleFiberValues hp hs)) : ℕ :=
  fiberMultiplicity hp hs b.val - 1

theorem multipleFiberWeight_pos (b : ↥(multipleFiberValues hp hs)) :
    0 < multipleFiberWeight hp hs b := Nat.sub_pos_of_lt b.property

/-- The line of the finite sum of the primitive multiple fibers with the
multiplicity of each decreased by one. -/
def multipleFiberLine : LineCocycle E X
    (∀ b : ↥(multipleFiberValues hp hs), ↥(divisorComponents (fiberDivisorSection hp b.val)) → X) :=
  let := (finite_multipleFiberValues hp hs).fintype
  weightedTensor (fun b : ↥(multipleFiberValues hp hs) ↦ primitiveFiberLine hp hs b.val) (multipleFiberWeight hp hs)

/-- The product of the corresponding powers of the primitive sections. -/
def multipleFiberSection : (multipleFiberLine hp hs).sections :=
  let := (finite_multipleFiberValues hp hs).fintype
  weightedSection (fun b : ↥(multipleFiberValues hp hs) ↦ primitiveFiberLine hp hs b.val)
    (fun b ↦ primitiveFiberSection hp hs b.val)
    (multipleFiberWeight hp hs)

end ComplexGeometry
