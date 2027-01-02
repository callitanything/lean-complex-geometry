module

public import ComplexGeometry.Sheaf.InverseImage.Germ.RestrictedStalk
public import ComplexGeometry.Sheaf.InverseImage.Germ.GermProduct
import ComplexGeometry.Sheaf.InverseImage.Germ.RestrictedLinear
import ComplexGeometry.Sheaf.Stalk.StalkScalarAction

/-!
# Linearity on the ambient stalks of a morphism of restricted sheaves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.OpenImage

open CategoryTheory Opposite Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
open holomorphicGerms
open scoped moduleStalk

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {L M : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U : Opens X} {x : X}
  (g : restrict U L ⟶ restrict U M) (hx : x ∈ U)

theorem onStalk_add (v w : moduleStalk L x) :
    onStalk g hx (v + w) = onStalk g hx v + onStalk g hx w := by
  obtain ⟨V,i,hv,s,rfl⟩ := exists_moduleGerm v hx
  obtain ⟨W,j,hw,t,rfl⟩ := exists_moduleGerm w hv
  rw [← moduleGerm_res j hw s, ← map_add, onStalk_germ g (j.trans i) hw,
    onSections_add, map_add, onStalk_germ g (j.trans i) hw, onStalk_germ g (j.trans i) hw]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

theorem onStalk_smul_germ (a : holomorphicGerms E x) (v : moduleStalk L x) :
    onStalk g hx (a • v) = a • onStalk g hx v := by
  obtain ⟨V,i,hv,s,rfl⟩ := exists_moduleGerm v hx
  obtain ⟨W,j,hw,f,rfl⟩ := exists_ofOpen a hv
  rw [← moduleGerm_res j hw s, ofOpen_smul_moduleGerm, onStalk_germ g (j.trans i) hw,
    onStalk_germ g (j.trans i) hw, ofOpen_smul_moduleGerm]
  exact congrArg (moduleGerm M hw) (onSections_smul g (j.trans i) f _)

/-- On ambient stalks we can also use the linear structure over the ground field. -/
def onStalkLinear : moduleStalk L x →ₗ[ℂ] moduleStalk M x where
  toFun := onStalk g hx
  map_add' := onStalk_add g hx
  map_smul' c v := by
    change onStalk g hx (c • v) = c • onStalk g hx v
    rw [← constants_smul_moduleStalk, onStalk_smul_germ, constants_smul_moduleStalk]

def onStalkEquiv (e : restrict U L ≅ restrict U M) :
    moduleStalk L x ≃ₗ[ℂ] moduleStalk M x :=
  LinearEquiv.ofBijective (onStalkLinear e.hom hx) (bijective_onStalk hx e)

end ComplexGeometry.OpenImage
