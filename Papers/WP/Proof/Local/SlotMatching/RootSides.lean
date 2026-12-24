import Papers.WP.Proof.Local.SlotMatching.Objects

/-! Read an actual nominal whole matching back as a COMPLETE physical root
labelling. This is finite data, with both loop germs retained individually. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.SlotMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.CarrierRecords WP.V5.CutEdgeReindex WP.Critical

/-- Actual complete root sides under ONLY a change of ordered edge names. -/
def edgeSideEquiv {n r s:ℕ}(D:MulticurveCutData n r)(e:Fin s≃Fin r)(c:Fin D.components) :
    CarrierSide (edgePullback D e) c≃CarrierSide D c :=
  (halfSideEquiv e).subtypeEquiv (by intro q;rfl)

variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)(p:SlotPattern k)

def matchingSideEquiv (M:NominalMatching D c p) :
    CarrierSide D c≃CarrierSide ((skeleton p).cutData M.1 M.2.1) (root p) := by
  rcases M with ⟨gen,cusps,e,I,hroot⟩
  let Q:MulticurveCutData n (Fintype.card p.Edge):=(skeleton p).cutData gen cusps
  let side:CarrierSide D c≃CarrierSide (edgePullback Q e) (root p):=
    I.halfEdgeEquiv.subtypeEquiv (by
      intro q
      rw [I.halfEdgeEquiv_incidence,←hroot]
      exact I.vertexEquiv.injective.eq_iff.symm)
  exact side.trans (edgeSideEquiv Q e (root p))

/-- ALL original source slots, including both slots in every pair. -/
def labOfMatching (M:NominalMatching D c p) : Fin k≃CarrierSide D c :=
  (labData p M.1 M.2.1).trans (matchingSideEquiv D c p M).symm

theorem matchingSideEquiv_lab (M:NominalMatching D c p)(i:Fin k) :
    matchingSideEquiv D c p M (labOfMatching D c p M i)=labData p M.1 M.2.1 i :=
  (matchingSideEquiv D c p M).apply_symm_apply _

/-- Literal edge-and-germ equality, stronger than physical length equality. -/
theorem labOfMatching_complete (M:NominalMatching D c p)(i:Fin k) :
    (halfSideEquiv M.2.2.1)
      (M.2.2.2.val.halfEdgeEquiv (labOfMatching D c p M i).val)=
      (labData p M.1 M.2.1 i).val := by
  have h:=congrArg Subtype.val (matchingSideEquiv_lab D c p M i)
  rcases M with ⟨gen,cusps,e,I,hroot⟩
  exact h

end WP.V5.SlotMatching
