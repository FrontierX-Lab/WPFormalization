import Papers.WP.Proof.Critical.TrueCutRecording.Classification
import Papers.WP.Proof.Critical.CutRealizationTransport

/-! OWN finite weights of true roots, independent of an orbit's geometric
interpretation. All formal half-sides survive cut isomorphisms. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.TrueCutExpectation
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Critical WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicCusps
open TrueCutRecording

abbrev NumericBadRoot {n r : ℕ} (D : MulticurveCutData n r) (C : ℝ) :=
  {c : Fin D.components // (WP.complexity (D.genus c) (D.boundaryCount c):ℝ)≤C ∧
    ¬(D.genus c=0 ∧ CutGraphData.cuspCount D c=2 ∧ CutGraphData.degree D c=1)}

def rootWeight {n r : ℕ} (D : MulticurveCutData n r) (C : ℝ) : ℕ :=
  Fintype.card (NumericBadRoot D C)

def rootEquiv {n r : ℕ} {D E : MulticurveCutData n r}
    (f : D.Isomorphism E) (C : ℝ) : NumericBadRoot D C ≃ NumericBadRoot E C :=
  f.vertexEquiv.subtypeEquiv (by
    intro c
    have hg:=f.genus_eq c
    have hb:=f.boundaryCount_eq c
    have hc:=f.cuspCount_eq c
    have hd:=f.degree_eq c
    rw [hg,←hb,←hc,←hd])

theorem rootWeight_iso {n r : ℕ} {D E : MulticurveCutData n r}
    (f : D.Isomorphism E) (C : ℝ) : rootWeight D C=rootWeight E C :=
  Fintype.card_congr (rootEquiv f C)

theorem rootWeight_le_components {n r : ℕ} (D : MulticurveCutData n r) (C : ℝ) :
    rootWeight D C≤D.components := by
  exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) {n r : ℕ}
  (β : Fin n≃ParabolicCuspClass l.group) {W C : ℝ}

/-- Actual intrinsic Euler is identified before any scalar weight is used. -/
def actualRootEquiv (σ : Window B r W) :
    BadRoot B hc l β σ C ≃ NumericBadRoot (descriptor B hc l β σ) C :=
  (Equiv.refl _).subtypeEquiv (by
    intro c
    have he:=OriginalMarkedCut.pieceAt_negativeEuler B hc l (nativeTuple B hc l σ)
      (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ)
      (nativeTuple_disjoint B hc l σ) β c
    change (piece B hc l β σ c).model.negativeEuler=
      WP.complexity ((descriptor B hc l β σ).genus c)
        ((descriptor B hc l β σ).boundaryCount c) at he
    change (_≤C ∧ _)↔(_≤C ∧ _)
    simp only [Equiv.refl_apply,he])

theorem actualRoot_card (σ : Window B r W) :
    Fintype.card (BadRoot B hc l β σ C)=rootWeight (descriptor B hc l β σ) C :=
  Fintype.card_congr (actualRootEquiv B hc l β σ)

end WP.V5.Stage1.TrueCutExpectation
