module

public import ComplexGeometry.Surface.Elliptic.Period.FibreMultiplicity
public import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues

/-!
# Finiteness of the multiple fibres and their weighted sum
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

/-- Values with a nontrivial common factor in their fibre multiplicities. -/
def multipleFibreValues : Set B := {b | 1 < fibreMultiplicity hp hs b}

theorem multipleFibreValues_subset_criticalValues :
    multipleFibreValues hp hs ⊆ p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)} := by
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
  exact (show 1 < fibreMultiplicity hp hs b from hb).ne'
    (fibreMultiplicity_regular hp hs e b hd)

theorem finite_multipleFibreValues : (multipleFibreValues hp hs).Finite := by
  let : CompactSpace B := hs.compactSpace hp.continuous
  exact (finite_criticalValues_curve hp hp.continuous.isClosedMap).subset
    (multipleFibreValues_subset_criticalValues hp hs)

/-- Coefficient of a primitive fibre in the canonical bundle formula. -/
def multipleFibreWeight (b : ↥(multipleFibreValues hp hs)) : ℕ :=
  fibreMultiplicity hp hs b.val - 1

theorem multipleFibreWeight_pos (b : ↥(multipleFibreValues hp hs)) :
    0 < multipleFibreWeight hp hs b := Nat.sub_pos_of_lt b.property

/-- The line of the finite sum of the primitive multiple fibres with the
multiplicity of each decreased by one. -/
def multipleFibreLine : LineCocycle E X
    (∀ b : ↥(multipleFibreValues hp hs), ↥(divisorComponents (fibreDivisorSection hp b.val)) → X) :=
  let := (finite_multipleFibreValues hp hs).fintype
  weightedTensor (fun b : ↥(multipleFibreValues hp hs) ↦ primitiveFibreLine hp hs b.val) (multipleFibreWeight hp hs)

/-- The product of the corresponding powers of the primitive sections. -/
def multipleFibreSection : (multipleFibreLine hp hs).sections :=
  let := (finite_multipleFibreValues hp hs).fintype
  weightedSection (fun b : ↥(multipleFibreValues hp hs) ↦ primitiveFibreLine hp hs b.val)
    (fun b ↦ primitiveFibreSection hp hs b.val)
    (multipleFibreWeight hp hs)

end ComplexGeometry
