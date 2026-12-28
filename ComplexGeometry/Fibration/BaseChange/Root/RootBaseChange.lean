module

public import ComplexGeometry.LineBundle.Root.Presentation.Projection
public import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter

/-!
# The finite map from the root cover onto the power base change
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

/-- The analytic equation of the power base change, with the subspace topology. -/
abbrev PowerBaseChange {X : Type*} (f : X → ℂ) (n : ℕ) :=
  {p : X × ℂ // p.2 ^ n = f p.1}

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)

/-- The map over the given base and root coordinates. -/
def toBaseChange (r : D.Cover) : PowerBaseChange f D.multiplicity :=
  ⟨(D.projection r, D.parameter r), D.parameter_pow r⟩

theorem surjective_toBaseChange : Surjective D.toBaseChange := by
  intro y
  rcases y with ⟨⟨x, z⟩, hzpow⟩
  by_cases hz : z = 0
  · subst z
    obtain ⟨r, hr⟩ := D.surjective_projection x
    have hfx : f x = 0 := by simpa [zero_pow D.positive.ne'] using hzpow.symm
    have hzero : D.parameter r = 0 := D.parameter_eq_zero_iff r |>.mpr (hr ▸ hfx)
    refine ⟨r, ?_⟩
    apply Subtype.ext
    simp [toBaseChange, hr, hzero]
  · obtain ⟨r, hr, _⟩ := D.existsUnique_over_ne_zero x z hz hzpow
    refine ⟨r, ?_⟩
    apply Subtype.ext
    simp [toBaseChange, hr.1, hr.2]

theorem injOn_toBaseChange : InjOn D.toBaseChange {r | D.parameter r ≠ 0} := by
  intro a ha b hb hab
  have he := congrArg Subtype.val hab
  have hbase : D.projection a = D.projection b := congrArg Prod.fst he
  have hpar : D.parameter a = D.parameter b := congrArg Prod.snd he
  obtain ⟨r, hr, hu⟩ := D.existsUnique_over_ne_zero (D.projection a) (D.parameter a) ha
    (D.parameter_pow a)
  have ha' : a = r := hu a ⟨rfl, rfl⟩
  have hb' : b = r := hu b ⟨hbase.symm, hpar.symm⟩
  exact ha'.trans hb'.symm

theorem card_toBaseChange_zero (x : M) (hx : f x = 0) :
    Nat.card {r : D.Cover // (D.toBaseChange r).val = (x, 0)} = D.multiplicity := by
  let e : {r : D.Cover // (D.toBaseChange r).val = (x, 0)} ≃
      {r : D.Cover // D.projection r = x} := Equiv.subtypeEquivRight (fun r ↦ by
    constructor
    · intro h
      exact congrArg Prod.fst h
    · intro h
      have hz : D.parameter r = 0 := (D.parameter_eq_zero_iff r).mpr (h ▸ hx)
      change (D.projection r, D.parameter r) = (x, 0)
      simp [h, hz])
  exact (Nat.card_congr e).trans (D.card_projection x)

variable [IsManifold 𝓘(ℂ, E) ∞ M]

theorem continuous_toBaseChange : Continuous D.toBaseChange := by
  exact (D.isLocalDiffeomorph_projection.contMDiff.continuous.prodMk D.contMDiff_parameter.continuous).subtype_mk _

theorem isProperMap_toBaseChange [T2Space M] : IsProperMap D.toBaseChange := by
  have hg : Continuous (fun y : PowerBaseChange f D.multiplicity ↦ y.val.1) :=
    continuous_fst.comp continuous_subtypeVal
  apply isProperMap_of_comp_of_t2 D.continuous_toBaseChange hg
  simpa only [Function.comp_def, toBaseChange] using D.isProperMap_projection

end RootPresentation

end ComplexGeometry
