module

import ComplexGeometry.Surface.Inoue.Period.TubeBetti
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Surface.Inoue.Family.InoueOverOpen
public import ComplexGeometry.Topology.Period.Cocycle.PeriodPotential
import ComplexGeometry.Surface.Inoue.Period.TubePeriod
import ComplexGeometry.Topology.Betti.BettiCharacter

/-!
# The first Betti number for a map with Inoue regular fibers

The smooth fibers are the actual level sets with the atlas induced by
the submersion theorem. Closedness of the map is sufficient. No marked
action, locally trivial holomorphic model or deformation theorem is an
input.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u

variable {E F : Type*} {M B : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B] {π : M → B}
  (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ π)
  (hc : IsClosedMap π)
  (h : ∀ b (hb : ∀ x, π x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x)),
    letI := (regularFiberAtlas e hp b hb).chartedSpace; IsInoueSurface F (π ⁻¹' {b}))

include hc h

theorem exists_inoue_open_of_regular [Nonempty B] :
    ∃ V : Opens B, HasInoueFibersOn e hp V ∧ IsDiscrete (V : Set B)ᶜ ∧
      (V : Set B).Nonempty ∧ ∀ b, b ∈ V ↔ ∀ x, π x = b →
        Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x) := by
  obtain ⟨ho,hd⟩ := closed_discrete_criticalValues_curve hp hc
  let V : Opens B := ⟨_,ho.isOpen_compl⟩
  have hv (b : B) : b ∈ V ↔ ∀ x, π x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x) := by
    change b ∉ π '' _ ↔ _
    exact ⟨fun hb x hx ↦ of_not_not fun hn ↦ hb ⟨x,hn,hx⟩,
      fun hr ⟨x,hn,hx⟩ ↦ hn (hr x hx)⟩
  obtain ⟨b,hb⟩ := (dense_regularValues_curve_of_isClosedMap hp hc).nonempty
  refine ⟨V,⟨fun b ↦ (hv b).mp,fun c h' ↦ h c ((hv c).mp h')⟩,?_,⟨b,(hv b).mpr hb⟩,hv⟩
  change IsDiscrete (_ᶜᶜ : Set B)
  rwa [compl_compl]

omit hc in
theorem hasInoueFibersOn_regularValueOpen (hpr : IsProperMap π) :
    HasInoueFibersOn e hp (regularValueOpen e hp hpr) :=
  ⟨fun b ↦ (mem_regularValueOpen e hp hpr b).mp,
    fun b hb ↦ h b ((mem_regularValueOpen e hp hpr b).mp hb)⟩

variable [T2Space M] [T2Space B] [ConnectedSpace M]

theorem exists_positive_period_of_inoue_regularFibers :
    ∃ L : FirstHomology M →+ ℝ, HasPeriodPotential L ∧ L ≠ 0 ∧
      ∀ b, (∀ x, π x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x)) →
        ∃ a : FirstHomology (π ⁻¹' {b}), 0 < L (FirstHomology.map
          (⟨Subtype.val,continuous_subtypeVal⟩ : C(π ⁻¹' {b},M)) a) := by
  let : Nonempty B := Nonempty.map π inferInstance
  obtain ⟨V,hV,hd,hn,hb⟩ := exists_inoue_open_of_regular e hp hc h
  obtain ⟨L,hL,hne,hpos⟩ := hV.exists_positive_period hd hn
  exact ⟨L,hL,hne,fun b h' ↦ hpos b ((hb b).mpr h')⟩

theorem firstBettiNumber_pos_of_inoue_regularFibers : 0 < firstBettiNumber M := by
  obtain ⟨_,_,hne,_⟩ := exists_positive_period_of_inoue_regularFibers e hp hc h
  exact firstBettiNumber_pos_of_character hne

theorem firstBettiNumber_add_one_le_of_inoue_regularFibers [PreconnectedSpace B] :
    firstBettiNumber B + 1 ≤ firstBettiNumber M := by
  let : Nonempty B := Nonempty.map π inferInstance
  obtain ⟨V,hV,hd,hn,_⟩ := exists_inoue_open_of_regular e hp hc h
  exact hV.firstBettiNumber_add_one_le hd hn

omit h in
theorem exists_regular_not_isInoueSurface (hz : firstBettiNumber M = 0) :
    ∃ b, ∃ hb : ∀ x, π x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x),
      letI := (regularFiberAtlas e hp b hb).chartedSpace
      ¬ IsInoueSurface F (π ⁻¹' {b}) := by
  by_contra! hn
  exact (firstBettiNumber_pos_of_inoue_regularFibers e hp hc hn).ne' hz

end ComplexGeometry
