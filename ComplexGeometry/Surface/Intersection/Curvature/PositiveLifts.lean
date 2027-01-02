module

import ComplexGeometry.Surface.Intersection.Curvature.Blowup
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Blowup.Canonical.Modification
public import ComplexGeometry.Surface.Intersection.Pairing.ChernPairing
import ComplexGeometry.Surface.Intersection.Curvature.Pairing
import ComplexGeometry.Surface.Intersection.Positive.IntegralExpansion
import ComplexGeometry.Surface.Period.Pointwise.ExceptionalPairings
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Positive square from lifted representatives
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Curvature
set_option maxHeartbeats 2250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℂ,E)
local notation "D" => 𝓘(ℝ,ℂ)
local notation "J" => 𝓘(ℂ)

open RiemannSphere PointBlowup LineCocycle
open scoped RiemannSphere

variable [T2Space M] (e : E ≃L[ℂ] ℂ × ℂ) (p : M)
  (q : PointBlowup e p)

open Module

variable [CompactSpace M] [ConnectedSpace M]

variable [Subsingleton (holomorphicCohomology E M 1)]

include e p q in
theorem positive_of_lifts
    (hq : ∀ z, exceptional e p z ≠ q)
    (hl : ∀ z, ∃ L : LineCocycle E M M, surfaceIntegralDuality M
      (finrank_eq_two e) L.firstChern = z) :
    ∃ L : LineCocycle E M M, 0 < L.intersectionNumber (finrank_eq_two e) L := by
  let h := finrank_eq_two e
  let I := Fin (finrank ℤ (IntegralHomology M 2))
  obtain ⟨w,z,hpair⟩ := Betti.integral_pairs M h
  choose x hx using fun i : I ↦ hl (w i)
  choose y hy using fun i : I ↦ hl (z i)
  have := preserved e p 1
  have := preserved e q 1
  let X := fun i ↦ up e p q (x i)
  let Y := fun i ↦ up e p q (y i)
  let a : Weight (firstMinus e p q) := (weight_exists _).some
  let b : Weight (secondMinus e p q) := (weight_exists _).some
  let c : ∀ i, Weight (X i) := fun i ↦ (weight_exists _).some
  let g : ∀ i, Weight (Y i) := fun i ↦ (weight_exists _).some
  let r := forms (M:=PointBlowup e q) h
  have hm : (secondMinus e p q).intersectionNumber h (firstMinus e p q) = 0 :=
    (intersectionNumber_comm _ _ _).trans (mixed_square _ _ _)
  have hsym : (surfaceIntersectionForm (PointBlowup e q) h).IsSymm :=
    ⟨surfaceIntersectionForm_comm h⟩
  have hd : Fintype.card I + 2 = finrank ℤ (IntegralHomology (PointBlowup e q) 2) := by
    rw [increment e q,increment e p, Fintype.card_fin]
  have hxx : ∀ i j, (X i).intersectionNumber h (X j) = surfacePairing M h (w i) (w j) := by
    intro i j
    rw [up_pair e p q (x i) (x j),intersectionNumber_eq_surfacePairing,hx,hx]
  have hxy : ∀ i j, (X i).intersectionNumber h (Y j) = if i = j then 1 else 0 := by
    intro i j
    rw [up_pair e p q (x i) (y j),intersectionNumber_eq_surfacePairing,hx,hy,hpair]
  obtain ⟨v,hv⟩ := integer_positive h (surfacePairing M h) r
    (e:=(firstMinus e p q).eulerClass) (f:=(secondMinus e p q).eulerClass)
    (A:=a.form) (B:=b.form) ⟨_,_,a,rfl,rfl⟩ ⟨_,_,b,rfl,rfl⟩ a.invariant b.invariant
    (first_square e p q) (second_square e p q) (mixed_square e p q) hm
    (exceptional_independent e p q hq a b) hsym w
    (fun i ↦ (X i).eulerClass) (fun i ↦ (Y i).eulerClass)
    (fun i ↦ (c i).form) (fun i ↦ (g i).form)
    (fun i ↦ ⟨_,_,c i,rfl,rfl⟩) (fun i ↦ ⟨_,_,g i,rfl,rfl⟩)
    (fun i ↦ up_first e p q (x i)) (fun i ↦ up_first e p q (y i))
    (fun i ↦ up_second e p q (x i)) (fun i ↦ up_second e p q (y i)) hxx hxy hd
  obtain ⟨L,hL⟩ := hl v
  exact ⟨L,by rwa [intersectionNumber_eq_surfacePairing,hL]⟩

end ComplexGeometry.SurfaceAnalysis.Curvature
