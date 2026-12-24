import Papers.WP.Proof.Local.CuspLabels.Conjugator
import Mathlib.SetTheory.Cardinal.Finite

/-! Labels are the original genuine maximal-parabolic labels, assigned to
actual cut components by their actual unique fixed vertices. No numeric cusp
incidence or chosen topology labels replace these objects. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.CuspLabels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.FN
variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

def cuspVertex {n : ℕ} (P : PeripheralSystem Gamma n) (j : Fin n) : Vertex Gamma cut :=
  nonaxialVertex Gamma cut (P.generator j) (P.primitive j) (parabolic_not_axial (P.parabolic j))

lemma cuspVertex_fixed {n : ℕ} (P : PeripheralSystem Gamma n) (j : Fin n) :
    P.generator j ∈ componentStabilizer Gamma cut (cuspVertex Gamma cut P j) :=
  nonaxialVertex_fixed Gamma cut (P.generator j) (P.primitive j) (parabolic_not_axial (P.parabolic j))

/-- The subset of ORIGINAL labels whose genuine cusp lies in this actual
DOWNSTAIRS component. Upstairs based representatives are kept separately. -/
def CuspLabel {n : ℕ} (P : PeripheralSystem Gamma n) (c : Vertex Gamma cut) :=
  {j : Fin n // downstairsComponent Gamma cut (cuspVertex Gamma cut P j) = downstairsComponent Gamma cut c}

instance cuspLabel_finite {n : ℕ} (P : PeripheralSystem Gamma n) (c : Vertex Gamma cut) :
    Finite (CuspLabel Gamma cut P c) := by
  unfold CuspLabel
  infer_instance

def cuspCount {n : ℕ} (P : PeripheralSystem Gamma n) (c : Vertex Gamma cut) : ℕ :=
  Nat.card (CuspLabel Gamma cut P c)

def cuspIndex {n : ℕ} (P : PeripheralSystem Gamma n) (c : Vertex Gamma cut) :
    Fin (cuspCount Gamma cut P c) ≃ CuspLabel Gamma cut P c := by
  let _ : Fintype (CuspLabel Gamma cut P c) := Fintype.ofFinite _
  exact (Fintype.equivFinOfCardEq (by exact Nat.card_eq_fintype_card.symm)).symm

lemma cuspCount_le {n : ℕ} (P : PeripheralSystem Gamma n) (c : Vertex Gamma cut) :
    cuspCount Gamma cut P c ≤ n := by
  have hh := Nat.card_le_card_of_injective (fun j : CuspLabel Gamma cut P c => j.val) Subtype.val_injective
  simpa only [cuspCount,Nat.card_fin] using hh

lemma conjugate_fixes_iff_vertex (hs : IsSimpleCut Gamma cut) (p : Deck Gamma)
    (hp : IsPrimitiveDeck Gamma p) (hn : ¬IsAxial (p : PSL2)) (g : Deck Gamma) (c : Vertex Gamma cut) :
    g*p*g⁻¹ ∈ componentStabilizer Gamma cut c ↔
      componentAction Gamma cut g (nonaxialVertex Gamma cut p hp hn) = c := by
  let _ : MulAction (Deck Gamma) (Vertex Gamma cut) := vertexMulAction Gamma cut
  constructor
  · intro hc
    have hc' : (g*p*g⁻¹) • c = c := hc
    have hh := congrArg (fun z => g⁻¹ • z) hc'
    have hpgi : p ∈ componentStabilizer Gamma cut (g⁻¹ • c) := by
      change p • (g⁻¹ • c) = g⁻¹ • c
      simpa only [mul_smul,inv_smul_smul] using hh
    have he := nonaxialVertex_eq_of_fixed Gamma cut hs p hp hn (g⁻¹ • c) hpgi
    change g • nonaxialVertex Gamma cut p hp hn = c
    rw [he,smul_inv_smul]
  · intro he
    have hpfix : p • nonaxialVertex Gamma cut p hp hn = nonaxialVertex Gamma cut p hp hn := nonaxialVertex_fixed Gamma cut p hp hn
    change (g*p*g⁻¹) • c = c
    change g • nonaxialVertex Gamma cut p hp hn = c at he
    rw [← he]
    simp only [mul_smul,inv_smul_smul,hpfix]

/-- Label incidence is EQUIVALENT to a simultaneous actual conjugate lying
in the actual stabilizer. This is proved, not a cusp/carrier interface field. -/
theorem label_assigned_iff {n : ℕ} (P : PeripheralSystem Gamma n) (hs : IsSimpleCut Gamma cut)
    (c : Vertex Gamma cut) (j : Fin n) :
    downstairsComponent Gamma cut (cuspVertex Gamma cut P j) = downstairsComponent Gamma cut c ↔
      ∃ g : Deck Gamma, g*(P.generator j)*g⁻¹ ∈ componentStabilizer Gamma cut c := by
  rw [CutTree.Classical.downstairs_component_orbit Gamma cut hs]
  apply exists_congr
  intro g
  exact (conjugate_fixes_iff_vertex Gamma cut hs (P.generator j) (P.primitive j)
    (parabolic_not_axial (P.parabolic j)) g c).symm

end WP.V5.Local.CuspLabels
