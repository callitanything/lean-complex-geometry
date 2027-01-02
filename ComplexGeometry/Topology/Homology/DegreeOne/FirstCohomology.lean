module

public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

/-!
# Degree-one singular cohomology and additive characters

The lifted integral coefficients agree with those in the edge
presentation. The comparison is natural for every continuous map and
works for arbitrary abelian groups, including torsion groups.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology TensorProduct
open scoped ENat

namespace ComplexGeometry

universe u

attribute [local instance 2000] ModuleCat.instLinear

/-- Singular cohomology in degree one with coefficients in an abelian group. -/
abbrev FirstCohomology (X A : Type u) [TopologicalSpace X] [AddCommGroup A] : Type u :=
  (TopCat.of X).singularCohomology Singular.integerCoefficients.{u} ℤ (ModuleCat.of.{u} ℤ A) 1

namespace FirstCohomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (A : Type u) [AddCommGroup A]

/-- The pullback on singular cohomology in degree one along a continuous map `f : X → Y`, from the
cohomology of `Y` to that of `X`. -/
abbrev map (f : C(X, Y)) : FirstCohomology Y A →+ FirstCohomology X A :=
  (TopCat.singularCohomologyMap (R := Singular.integerCoefficients.{u}) (k := ℤ)
    (M := ModuleCat.of.{u} ℤ A) (TopCat.ofHom f) 1).hom.toAddMonoidHom

/-- Evaluation of a cocycle on classes of integral one-cycles. -/
def characters (X : Type u) [TopologicalSpace X] :
    FirstCohomology X A ≃+ (FirstHomology X →+ A) := by
  let aux (P : ModuleCat.{u} ℤ) : (P ⟶ ModuleCat.of.{u} ℤ A) ≃+ (P →+ A) := by
    let g (φ : P →+ A) : P ⟶ ModuleCat.of.{u} ℤ A := ModuleCat.ofHom {
      toFun := φ
      map_add' := φ.map_add
      map_smul' := by
        intro z x
        change φ (P.isModule.smul z x) = z • φ x
        rw [int_smul_eq_zsmul P.isModule]
        exact map_zsmul φ z x }
    refine { toFun := fun φ ↦ φ.hom.toAddMonoidHom
             invFun := g
             left_inv := ?_, right_inv := ?_, map_add' := ?_ }
    · intro φ
      ext x
      rfl
    · intro φ
      ext x
      rfl
    · intro φ ψ
      ext x
      rfl
  exact ((TopCat.of X).singularKroneckerEquivOne (R := Singular.integerCoefficients.{u})
    (ModuleCat.of.{u} ℤ A)).toAddEquiv.trans (aux _)

theorem characters_map (f : C(X, Y)) (α : FirstCohomology Y A) :
    characters A X (map A f α) = (characters A Y α).comp (FirstHomology.map f) := by
  ext c
  have hX := TopCat.singularKroneckerEquivOne_apply (R := Singular.integerCoefficients.{u})
    (TopCat.of X) (ModuleCat.of.{u} ℤ A) (map A f α)
  have hY := TopCat.singularKroneckerEquivOne_apply (R := Singular.integerCoefficients.{u})
    (TopCat.of Y) (ModuleCat.of.{u} ℤ A) α
  calc
    characters A X (map A f α) c =
        ((TopCat.of X).singularKronecker ℤ 1 (map A f α)).hom c :=
      congrArg (fun h ↦ h.hom c) hX
    _ = ((TopCat.of Y).singularKronecker ℤ 1 α).hom (FirstHomology.map f c) := by
      exact ConcreteCategory.congr_hom
        (TopCat.singularKronecker_naturality (R := Singular.integerCoefficients.{u})
          (M := ModuleCat.of.{u} ℤ A) (TopCat.ofHom f) ℤ 1 α) c
    _ = ((characters A Y α).comp (FirstHomology.map f)) c :=
      congrArg (fun h ↦ h.hom (FirstHomology.map f c)) hY.symm

theorem injective_map {f : C(X, Y)} (hf : Function.Surjective (FirstHomology.map f)) :
    Function.Injective (map A f) := by
  intro α β h
  apply (characters A Y).injective
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  have hh := congrArg (fun z ↦ characters A X z x) h
  simpa only [characters_map, AddMonoidHom.comp_apply] using hh

theorem surjective_firstHomology_iff (f : C(X, Y)) :
    Function.Surjective (FirstHomology.map f) ↔
      ∀ (G : Type u) [AddCommGroup G], Function.Injective (map G f) := by
  constructor
  · intro hf G _
    exact injective_map G hf
  · intro h
    let Q := FirstHomology Y ⧸ (FirstHomology.map f).range
    let q : FirstHomology Y →+ Q := QuotientAddGroup.mk' (FirstHomology.map f).range
    have hcomp : q.comp (FirstHomology.map f) = 0 := by
      ext x
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      exact ⟨x, rfl⟩
    let α := (characters Q Y).symm q
    let β := (characters Q Y).symm 0
    have hm : map Q f α = map Q f β := by
      apply (characters Q X).injective
      rw [characters_map, characters_map]
      simp only [α, β, AddEquiv.apply_symm_apply, AddMonoidHom.zero_comp, hcomp]
    have hab := h Q hm
    have hq : q = 0 := by
      have he := congrArg (characters Q Y) hab
      simpa only [α, β, AddEquiv.apply_symm_apply] using he
    intro y
    have hy : q y = 0 := by rw [hq]; rfl
    have hy' : y ∈ (FirstHomology.map f).range := (QuotientAddGroup.eq_zero_iff _).mp hy
    exact hy'

end FirstCohomology

end ComplexGeometry
