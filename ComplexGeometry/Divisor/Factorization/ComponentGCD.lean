module

import ComplexGeometry.Divisor.Weight.WeightedPower
import ComplexGeometry.Divisor.Factorization.CommonRoots
public import ComplexGeometry.Curve.Germ.VanishingOrder
public import ComplexGeometry.Divisor.Weight.WeightedTensor
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology

/-!
# Coprimality for two pullbacks presented by components

No information about the intersections or the singular points of
the components is required for this obstruction.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}

variable (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

variable [ConnectedSpace M] [T2Space M] [T2Space B]
  [Nontrivial B] (hs : Surjective p) (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {ι : Type*} {A : LineCocycle ℂ B ι} {u v : A.sections} {b : B}

include hp hs hpr hconn

open LineCocycle

theorem coprime_gcd_of_presentations [Subsingleton (FirstHomology M)]
    {J K : Type*} [Fintype J] [Fintype K] [Nonempty J] {α : J → Type*} {β : K → Type*}
    {L : ∀ j, LineCocycle E M (α j)} {N : ∀ i, LineCocycle E M (β i)}
    {s : ∀ j, (L j).sections} {t : ∀ i, (N i).sections} {m : J → ℕ} {n : K → ℕ}
    (hm : ∀ j, 0 < m j) (hu : A.vanishingOrder u b = 1) (hv : v.val b ≠ 0)
    (hu' : Presents L s m (A.pullbackSections hp u))
    (hv' : Presents N t n (A.pullbackSections hp v)) :
    (Finset.univ.gcd m).Coprime (Finset.univ.gcd n) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have hg : 0 < Finset.univ.gcd m :=
    Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (Finset.mem_univ j)) (hm j)
  exact coprime_of_section_roots hp hs hpr hconn hg hu hv
    hu'.hasSectionRoot_gcd hv'.hasSectionRoot_gcd

end ComplexGeometry
