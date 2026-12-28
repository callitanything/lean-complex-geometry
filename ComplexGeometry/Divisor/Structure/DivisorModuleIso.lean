module

public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
public import ComplexGeometry.LineBundle.Tensor.Iso

/-!
# Changing the equation and line in a divisor quotient
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

namespace LineCocycle

variable {E ι κ μ ν : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {A : LineCocycle E M μ} {P : LineCocycle E M ν}
  {s : L.sections} {t : K.sections}

/-- A change of both the defining section and the line being restricted. -/
def divisorModuleIsoOfIso (e : L.Iso K) (h : e.sectionsEquiv s = t) (a : A.Iso P) :
    divisorModule s A ≅ divisorModule t P := by
  apply cokernel.mapIso _ _ ((e.power (-1)).tensor a).moduleIso a.moduleIso
  apply moduleMap_ext
  intro U u
  apply Subtype.ext
  funext y
  change a.hom.val y.val * ((contractSection s A).val y.val * u.val y) =
    (contractSection t P).val y.val * (((e.power (-1)).tensor a).hom.val y.val * u.val y)
  rw [contractSection_apply,contractSection_apply,← h,Iso.sectionsEquiv_apply]
  change _ = _ * ((e.hom.val y.val ^ (-1 : ℤ) * a.hom.val y.val) * _)
  rw [zpow_neg_one]
  have hn := e.ne_zero y.val
  field_simp

def divisorModuleIsoOfLine (s : L.sections) (a : A.Iso P) :
    divisorModule s A ≅ divisorModule s P :=
  divisorModuleIsoOfIso (LineCocycle.Iso.refl L) (by ext x; simp [Iso.refl,Hom.identity]) a

def divisorModuleIsoOfEquation (e : L.Iso K) (h : e.sectionsEquiv s = t)
    (A : LineCocycle E M μ) : divisorModule s A ≅ divisorModule t A :=
  divisorModuleIsoOfIso e h (LineCocycle.Iso.refl A)

end LineCocycle

end ComplexGeometry
