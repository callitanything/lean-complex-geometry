module
import ComplexGeometry.Fibration.BaseChange.MatchedFiberCover
public import Mathlib.Algebra.Polynomial.Roots
public import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLiftGerms
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Surface.Elliptic.Period.LocalFiberPower

/-! # Finite fibers of the lift-germ covering -/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open TauCeti.RiemannSurface

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity hp hs b)

include hp hs hq hqclosed hf hmatch in
/-- Matching finite curve-map fibers give finite fibers of the lift-germ projection. -/
theorem finite_holomorphicLiftBase_fiber (x : X) :
    Finite {y : HolomorphicLiftSpace E p q // holomorphicLiftBase E p q y = x} := by
  obtain ⟨g,hg,_,_,hpow⟩ := primitiveFiber_local_power hp hs (p x) rfl
  obtain ⟨U,hx,_,A,H,_⟩ := exists_powerData_of_local_power_at hp hs hq hqclosed hf hmatch x g hg hpow
  let n := fiberMultiplicity hp hs (p x)
  have hn : 0 < n := fiberMultiplicity_pos hp hs (p x)
  let : Finite ↥(q ⁻¹' {p x}) := (hf (p x)).to_subtype
  have hroots : {z : ℂ | z ^ n = 1}.Finite := by
    have hh := Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hn (1 : ℂ))
    convert hh using 1
    ext z
    simp [Polynomial.IsRoot, sub_eq_zero]
  let : Finite {z : ℂ // z ^ n = 1} := hroots.to_subtype
  let xu : U := ⟨x,hx⟩
  let : Finite ((holomorphicLiftSheaf E p q).presheaf.stalk x) :=
    Finite.of_surjective (H.branchGerm xu) (H.branchGerm_surjective xu)
  let makePoint (t : (holomorphicLiftSheaf E p q).presheaf.stalk x) :
      {y : HolomorphicLiftSpace E p q // holomorphicLiftBase E p q y = x} :=
    ⟨⟨x,t⟩, by rw [holomorphicLiftBase_apply]⟩
  apply Finite.of_surjective makePoint
  intro ⟨⟨z,t⟩,hz⟩
  rw [holomorphicLiftBase_apply] at hz
  dsimp at hz
  subst z
  exact ⟨t,Subtype.ext rfl⟩
end ComplexGeometry
