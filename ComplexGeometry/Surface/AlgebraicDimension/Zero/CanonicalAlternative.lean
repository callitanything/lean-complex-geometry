module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.CanonicalObstruction
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.LineBundle.Morphism.Opposite
import ComplexGeometry.Surface.AlgebraicDimension.Zero.GenusOnePart

/-!
# Consequence of a nonempty pluricanonical divisor for the top-degree comparison
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
  (h₂ : 0 < finrank ℂ ((canonicalLine E X).cohomology 2))
  (hle : finrank ℂ (canonicalLine E X).sections + finrank ℂ ((canonicalLine E X).cohomology 1) ≤
    finrank ℂ ((canonicalLine E X).cohomology 2))

namespace LineCocycle

omit [T2Space X] in
/-- A morphism in the opposite direction would force the given
section to be nowhere zero. -/
theorem subsingleton_hom_tensor_of_zero {ι κ : Type*} {F : LineCocycle E X ι}
    {s : F.sections} (hs : s ≠ 0) (hz : ∃ x, s.val x = 0) (K : LineCocycle E X κ) :
    Subsingleton ((K.tensor F).Hom K) := by
  let e := K.tensorHomInsertion F
  have hn : e.sectionsEquiv s ≠ 0 := (map_ne_zero_iff _ e.sectionsEquiv.injective).mpr hs
  obtain ⟨x,hx⟩ := hz
  refine not_nontrivial_iff_subsingleton.mp (fun h ↦ ?_)
  obtain ⟨f,hf⟩ := exists_ne (0 : (K.tensor F).Hom K)
  exact Hom.nowhere_zero_of_opposite hn hf x (by rw [Iso.sectionsEquiv_apply,hx,mul_zero])

end LineCocycle

namespace IsMinimalSurface

include hm ha h₂ hle

/-- The witness retains the section and the full divisor to specify
exactly which line needs a top-degree comparison. -/
theorem exists_adjoint_obstruction {m : ℕ} (hp : 0 < m)
    {u : ((canonicalLine E X).power m).sections} (hu : u ≠ 0) (hz : ∃ x, u.val x = 0) :
    ∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
      DividesSection s u ∧ D.IsNumericallyConnected hm.dimension ∧
      F.intersectionNumber hm.dimension F = 0 ∧
      0 < finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) ∧
      Subsingleton (((canonicalLine E X).tensor F).Hom (canonicalLine E X)) := by
  obtain ⟨ι,F,s,D,hdiv,hc,hF,_⟩ := hm.exists_genus_one_part ha (Int.natCast_pos.mpr hp) hu hz
  have hs : s ≠ 0 := by
    obtain ⟨x,hx⟩ := D.dense.nonempty
    exact fun h ↦ hx (congrFun (congrArg Subtype.val h) x)
  exact ⟨ι,F,s,D,hdiv,hc,hF,hm.finrank_two_adjoint_pos ha hs hF.ge hp hu D hc h₂ hle,
    subsingleton_hom_tensor_of_zero hs hc.1 _⟩

/-- In the specified numerical range a nonnegative Kodaira dimension
gives either torsion or a discrepancy between the two dimensions
appearing in top-degree duality. No duality result is used here. -/
theorem torsion_or_top_degree_discrepancy (hk : kodairaDimension E X ≠ ⊥) :
    (canonicalLine E X).IsTorsion ∨
      ∃ (μ : Type) (A : LineCocycle E X μ),
        finrank ℂ (A.Hom (canonicalLine E X)) < finrank ℂ (A.cohomology 2) := by
  obtain ⟨m,hp,u,hu⟩ := kodairaDimension_ne_bot_iff_exists_section.mp hk
  by_cases hz : ∃ x, u.val x = 0
  · obtain ⟨ι,F,_,_,_,_,_,hpos,hhom⟩ := hm.exists_adjoint_obstruction ha h₂ hle hp hu hz
    right
    refine ⟨_,(canonicalLine E X).tensor F,?_⟩
    rwa [finrank_zero_of_subsingleton]
  · exact Or.inl ⟨m,hp,u,not_exists.mp hz⟩

end IsMinimalSurface

end ComplexGeometry
