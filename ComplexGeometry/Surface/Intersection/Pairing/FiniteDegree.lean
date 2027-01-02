module

import ComplexGeometry.Surface.Intersection.Pairing.DegreeFormula
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Euler.LineEulerPullback
import ComplexGeometry.Surface.Intersection.Pairing.IntersectionDegree

/-!
# Intersection numbers under maps of known fiber degree
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module Singular

open scoped TauCeti.ComplexManifold

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2)
  [CompactSpace X] [CompactSpace Y]
  {ι κ : Type*} {p : X → Y}

/-- The model spaces need not agree and the surfaces may have several components. -/
theorem intersectionNumber_pullback_diffeomorph (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y)
    (L : LineCocycle F Y ι) (P : LineCocycle F Y κ) :
    (L.pullback φ.contMDiff).intersectionNumber hE (P.pullback φ.contMDiff) =
      L.intersectionNumber hF P := by
  let f : C(X,Y) := ⟨φ,φ.continuous⟩
  have hs (y : Y) : ∃ x, Joined (f x) y ∧ f ⁻¹' {f x} ⊆ {x} ∧
      Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x) := by
    obtain ⟨x,rfl⟩ := φ.surjective y
    exact ⟨x, Joined.refl _, fun _ h ↦ φ.injective h,
      ((φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective⟩
  rw [intersectionNumber, intersectionNumber, eulerClass_pullback, eulerClass_pullback]
  exact intersectionForm_of_regular hE hF f φ.contMDiff hs _ _

variable [ConnectedSpace Y]

/-- A map may be ramified away from the selected fiber. -/
theorem intersectionNumber_pullback_of_regular_fiber (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    {y : Y} (hy : (p ⁻¹' {y}).Finite)
    (hd : ∀ x, p x = y → Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) p x))
    (L : LineCocycle F Y ι) (P : LineCocycle F Y κ) :
    (L.pullback hp).intersectionNumber hE (P.pullback hp) =
      (p ⁻¹' {y}).ncard * L.intersectionNumber hF P := by
  rw [intersectionNumber, intersectionNumber, eulerClass_pullback, eulerClass_pullback]
  exact intersectionForm_of_finite_regular_fiber hE hF ⟨p,hp.continuous⟩ hy
    (fun x _ ↦ hp x) hd _ _

theorem intersectionNumber_pullback_of_localDiffeomorph
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ y, Nat.card {x : X // p x = y} = n)
    (L : LineCocycle F Y ι) (P : LineCocycle F Y κ) :
    (L.pullback hp.contMDiff).intersectionNumber hE (P.pullback hp.contMDiff) =
      n * L.intersectionNumber hF P := by
  obtain ⟨y⟩ := ‹ConnectedSpace Y›.toNonempty
  have hy : (p ⁻¹' {y}).ncard = n := hc y
  have hf : (p ⁻¹' {y}).Finite := Set.finite_of_ncard_ne_zero (hy.trans_ne hn.ne')
  have hd (x : X) (_ : p x = y) : Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) p x) :=
    ((hp x).mfderivToContinuousLinearEquiv (by simp)).bijective
  rw [intersectionNumber_pullback_of_regular_fiber hE hF hp.contMDiff hf hd, hy]

end ComplexGeometry.LineCocycle
