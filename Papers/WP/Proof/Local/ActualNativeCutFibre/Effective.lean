import Papers.WP.Proof.Local.NativeCoreDeck.FiniteCut
import Papers.WP.Proof.Local.CosetUnfolding.SubgroupSurface
import Papers.WP.Proof.Geometry.CoherentSL.Restriction

/-! The effective PSL group of the literal actual finite-cut factory.
It is inherited from the SAME ambient lift. The complete quotient is not
assumed to have finite area. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.ActualCutFibre
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.CosetUnfolding
open WP.V5.Local.Joint WP.V5.Local.NativeCoreDeck WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
  (F : Finset (Classes.Primitive l.group)) (z : ℍ)

/-- Actual stabilizer inside the ORIGINAL effective ambient deck group. -/
def cutStabilizer : Subgroup (Deck Gamma) :=
  (FiniteCut.pieceStabilizer l.group F z).map l.equivalence.toMonoidHom

def cutSurface : SurfaceGroup := subgroupSurface Gamma (cutStabilizer Gamma l F z)

def cutLift : SL2Lift (cutSurface Gamma l F z).val.group :=
  restrictLift l _ (subgroupPSL_le Gamma (cutStabilizer Gamma l F z))

lemma cutStabilizer_mem (a : l.group) :
    l.equivalence a ∈ cutStabilizer Gamma l F z ↔
      a ∈ FiniteCut.pieceStabilizer l.group F z := by
  constructor
  · intro ha
    obtain ⟨b,hb,he⟩ := Subgroup.mem_map.mp ha
    exact (l.equivalence.injective he) ▸ hb
  · intro ha
    exact Subgroup.mem_map.mpr ⟨a,ha,rfl⟩

/-- The inherited lift is exactly the original real-matrix piece subgroup. -/
lemma cutLift_group : (cutLift Gamma l F z).group=FiniteCut.pieceGroup l.group F z := by
  ext M
  constructor
  · rintro ⟨b,rfl⟩
    let a := l.equivalence.symm (Subgroup.inclusion (subgroupPSL_le Gamma (cutStabilizer Gamma l F z)) b)
    apply Subgroup.mem_map.mpr
    refine ⟨a,(cutStabilizer_mem Gamma l F z a).mp ?_,rfl⟩
    dsimp only [a]
    rw [MulEquiv.apply_symm_apply]
    obtain ⟨c,hc,hcb⟩ := Subgroup.mem_map.mp b.property
    have he : Subgroup.inclusion (subgroupPSL_le Gamma (cutStabilizer Gamma l F z)) b=c :=
      Subtype.ext hcb.symm
    exact he ▸ hc
  · intro hM
    obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hM
    have haH := (cutStabilizer_mem Gamma l F z a).mpr ha
    let b : subgroupPSL Gamma (cutStabilizer Gamma l F z) :=
      ⟨l.equivalence a,Subgroup.mem_map.mpr ⟨l.equivalence a,haH,rfl⟩⟩
    refine ⟨b,?_⟩
    change (l.equivalence.symm (Subgroup.inclusion (subgroupPSL_le Gamma (cutStabilizer Gamma l F z)) b) : SL(2,ℝ))=(a : SL(2,ℝ))
    exact congrArg (fun c : l.group => (c : SL(2,ℝ))) (l.equivalence.symm_apply_apply a)

variable [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hf : OrbitSurface.area l.group univ ≠ ⊤)
  (hs : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (hz : z ∈ FiniteCut.cutOpen l.group F)

/-- This is the deck subgroup of the actual factory record, not an unrelated
abstract group or a chosen weak cut realization. -/
theorem actual_sourceDeck :
    sourceDeck (FiniteCut.finiteCutQuotientSurface l.group hf F hs hd z hz)=
      (cutSurface Gamma l F z).val.group :=
  finite_cut_sourceDeck l.group hf F hs hd z hz _ (cutLift Gamma l F z) (cutLift_group Gamma l F z)

theorem actual_regularity :
    DeckRegularity (FiniteCut.finiteCutQuotientSurface l.group hf F hs hd z hz) :=
  finite_cut_regularity l.group hf F hs hd z hz (cutSurface Gamma l F z)
    (cutLift Gamma l F z) (cutLift_group Gamma l F z)

end WP.V5.ActualCutFibre
