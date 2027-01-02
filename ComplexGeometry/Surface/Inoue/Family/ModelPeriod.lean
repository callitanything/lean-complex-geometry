module

import ComplexGeometry.Surface.Inoue.Period.RegularFiber
public import ComplexGeometry.Surface.Inoue.Family.Models
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import ComplexGeometry.Topology.Period.Cocycle.PeriodPotential
import ComplexGeometry.Fibration.Curve.CurveFiberPaths
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
import ComplexGeometry.Surface.Inoue.Upper.AnalyticExtension
import ComplexGeometry.Surface.Inoue.Upper.Family.Tube
import ComplexGeometry.Topology.Betti.BettiCharacter
import ComplexGeometry.Topology.Betti.VerticalCharacter

/-!
# Periods from local Inoue models over the regular values

Use only the local models as geometric input. They may include varying
parameters, and need not agree by the identity on overlaps.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u v

variable {E : Type*} {X : Type u} {B : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [LocallyCompactSpace B]

theorem isLocallyUpperFamily_tube_of_inoue_models {π : C(X,B)} {V : Opens B}
    (h : ∀ b ∈ V, HasInoueModelAt E π b) :
    IsLocallyUpperFamily 𝓘(ℂ,E)
      (⟨tubeProjection π.continuous V, continuous_tubeProjection _ _⟩ :
        C(fiberTube π.continuous V,V)) :=
  isLocallyUpperFamily_tube_of_patches fun b hb ↦ (h b hb).exists_patch

variable [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [ConnectedSpace X]
  {f : X → B} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f) (hc : IsClosedMap f)
  (h : ∀ b, (∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x)) →
    HasInoueModelAt E (⟨f,hf.continuous⟩ : C(X,B)) b)

include hc h

/-- A single character on the entire space detects a cycle in each regular
fiber. The hypotheses do not prescribe a stratification of the other fibers. -/
theorem exists_positive_period_of_inoue_models :
    ∃ M : FirstHomology X →+ ℝ, HasPeriodPotential M ∧ M ≠ 0 ∧
      ∀ b, (∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x)) →
        ∃ a : FirstHomology (f ⁻¹' {b}), 0 < M (FirstHomology.map
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(f ⁻¹' {b},X)) a) := by
  have : Nonempty B := Nonempty.map f (inferInstance : Nonempty X)
  obtain ⟨ho,hd⟩ := closed_discrete_criticalValues_curve hf hc
  let V : Opens B := ⟨_,ho.isOpen_compl⟩
  have hv (b : B) : b ∈ V ↔ ∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x) := by
    change b ∉ f '' _ ↔ _
    exact ⟨fun hb x hx ↦ of_not_not fun hn ↦ hb ⟨x,hn,hx⟩,
      fun hr ⟨x,hn,hx⟩ ↦ hn (hr x hx)⟩
  have hne : (V : Set B).Nonempty := by
    obtain ⟨b,hb⟩ := (dense_regularValues_curve_of_isClosedMap hf hc).nonempty
    exact ⟨b,(hv b).mpr hb⟩
  have hV := isLocallyUpperFamily_tube_of_inoue_models (V := V)
    (fun b hb ↦ h b ((hv b).mp hb))
  have hd' : IsDiscrete (V : Set B)ᶜ := by
    change IsDiscrete (_ᶜᶜ : Set B)
    rwa [compl_compl]
  obtain ⟨M,hp,hm,he⟩ := hV.exists_positive_period_of_fibers hf hd' hne
  exact ⟨M,hp,hm,fun b hb ↦ he b ((hv b).mpr hb)⟩

theorem firstBettiNumber_pos_of_inoue_models : 0 < firstBettiNumber X := by
  obtain ⟨_,_,hm,_⟩ := exists_positive_period_of_inoue_models hf hc h
  exact firstBettiNumber_pos_of_character hm

omit [ConnectedSpace X] in
theorem surjective_of_inoue_models : Surjective f := by
  have hd : Dense (range f) := (dense_regularValues_curve_of_isClosedMap hf hc).mono
    fun b hb ↦ (h b hb).isPathConnected_fiber.nonempty
  exact range_eq_univ.mp (hc.isClosed_range.closure_eq.symm.trans hd.closure_eq)

omit h in
theorem exists_regular_not_hasInoueModelAt (hb : firstBettiNumber X = 0) :
    ∃ b, (∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x)) ∧
      ¬ HasInoueModelAt E (⟨f,hf.continuous⟩ : C(X,B)) b := by
  by_contra! hn
  exact (firstBettiNumber_pos_of_inoue_models hf hc hn).ne' hb

omit hc h in
theorem firstBettiNumber_add_one_le_of_inoue_models {Y : Type u}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
    [T2Space Y] [LocallyCompactSpace Y] [Nontrivial Y]
    {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hc : IsClosedMap p)
    (h : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
      HasInoueModelAt E (⟨p,hp.continuous⟩ : C(X,Y)) b) :
    firstBettiNumber Y + 1 ≤ firstBettiNumber X := by
  have hs := surjective_firstHomology_map_curve_of_isClosedMap hp
    (surjective_of_inoue_models hp hc h)
    (fun b hb ↦ (h b hb).isPathConnected_fiber.isConnected.isPreconnected) hc
  obtain ⟨L,_,_,hL⟩ := exists_positive_period_of_inoue_models hp hc h
  obtain ⟨b,hb⟩ := (dense_regularValues_curve_of_isClosedMap hp hc).nonempty
  obtain ⟨a,ha⟩ := hL b hb
  exact firstBettiNumber_add_one_le_of_character hs
    (FirstHomology.map_fiber (⟨p,hp.continuous⟩ : C(X,Y)) (b := b) a) ha.ne'

end ComplexGeometry
