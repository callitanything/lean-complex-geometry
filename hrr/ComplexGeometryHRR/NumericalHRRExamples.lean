module

public import ComplexGeometryHRR.NumericalHRR
public import ComplexGeometry.Sheaf.Cohomology.Euler.EulerExact
public import ComplexGeometry.Sheaf.Module.Rank.FreeTupleCoherent
public import ComplexGeometry.Sheaf.Coherent.Basic
public import ComplexGeometry.Sheaf.Module.Coordinates.TupleStalkBasis
public import ComplexGeometry.Sheaf.DirectImage.Vanishing.ZeroImage
public import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism

@[expose] public section

/-! Edge cases and additivity for the characteristic number. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Module
open scoped ContDiff Manifold
namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

theorem chernCharacterToddNumber_rank_zero (hf : HolomorphicModule.HasLocalFrames N 0) :
    chernCharacterToddNumber N hf = 0 := by
  have hz : IsZero N := by
    rw [IsZero.iff_id_eq_zero]
    refine moduleStalkMap_ext fun x _ ↦ ?_
    obtain ⟨U,hx,s,hs⟩ := hf x
    apply (hs.stalkBasis hx).equivFun.injective
    exact Subsingleton.elim _ _
  rw [← hirzebruchRiemannRoch, moduleEulerChar_eq_zero_of_subsingleton
    (subsingleton_moduleCohomology_of_isZero hz), Int.cast_zero]

theorem chernCharacterToddNumber_dimension_zero {r : ℕ}
    (hf : HolomorphicModule.HasLocalFrames N r) (d : finrank ℂ E = 0) :
    chernCharacterToddNumber N hf = (finrank ℂ (moduleCohomology N 0) : ℚ) := by
  rw [← hirzebruchRiemannRoch_sum, d]
  simp

theorem chernCharacterToddNumber_add_of_shortExact
    {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))}
    (hs : S.ShortExact) {a b c : ℕ} (ha : HolomorphicModule.HasLocalFrames S.X₁ a)
    (hb : HolomorphicModule.HasLocalFrames S.X₂ b)
    (hc : HolomorphicModule.HasLocalFrames S.X₃ c) :
    chernCharacterToddNumber S.X₂ hb =
      chernCharacterToddNumber S.X₁ ha + chernCharacterToddNumber S.X₃ hc := by
  have hr := isCoherent_structureSheaf E X
  rw [← hirzebruchRiemannRoch, ← hirzebruchRiemannRoch, ← hirzebruchRiemannRoch,
    moduleEulerChar_add_of_shortExact hs (ha.isCoherent hr) (hb.isCoherent hr) (hc.isCoherent hr),
    Int.cast_add]

end ComplexGeometry
