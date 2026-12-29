module

public import ComplexGeometry.Surface.ProjectivePlane.RationalNet
public import ComplexGeometry.Surface.Ruled.Rational.RulingNet
public import ComplexGeometry.Surface.Classification.Table.NegativeBetti

/-!
# Rationality for a ruling with base of genus zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

/-- Resolve the pair on the ruled surface, then use the three
generators to produce the other projection to the projective plane. -/
theorem IsHolomorphicFibreBundle.isRationalSurface_of_genus_zero
    (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2) (hg : curveGenus B = 0)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    IsRationalSurface E X := by
  obtain ⟨Z,t,c,a,k,u,v,π,hπ,μ,H,hu,b,hb⟩ :=
    h.exists_triple_of_genus_zero d ha hg hne
  exact isRationalSurface_of_triple_on_modification d hπ hu b hb

theorem IsRuledSurface.isRationalSurface_iff_genus_zero {g : ℕ}
    (h : IsRuledSurface E X g) (ha : algebraicDimension E X = 2)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    IsRationalSurface E X ↔ g = 0 := by
  constructor
  · intro hr
    by_contra hn
    have hb := h.one_lt_firstBettiNumber (Nat.pos_of_ne_zero hn)
    rw [hr.firstBettiNumber_eq_zero] at hb
    exact (not_lt_of_ge (le_of_lt zero_lt_one)) hb
  intro hg
  obtain ⟨hd,B',t,c,i,u,k,v,n,q,hq,hb⟩ := h
  exact hb.isRationalSurface_of_genus_zero hd.dimension ha (hq.trans hg) hne

end ComplexGeometry
