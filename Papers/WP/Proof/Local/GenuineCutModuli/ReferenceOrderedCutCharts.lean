import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceOrderedCutCover

/-! All local charts of the ordered-cover action are actual translates of
original parent charts with restricted finite stabilizers. -/

noncomputable section
set_option autoImplicit false

open Set Topology MeasureTheory
open scoped MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.FN
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    {g n r : ℕ} {hg : WP.Stable g n} (S : ClassicalWPTypeSource B g n hg)
    (b : Fin r → Deck S.reference.val)

local notation "M" => MarkedClass S.referencePeripheral
local notation "K" => MappingClass S.referencePeripheral S.markingGroup
local notation "J" => referenceOrderedTupleStabilizer S.markingGroup b

local instance referenceChartAction : MulAction K M := S.markingAction.action

private theorem source_preserves_forget (k : K) (x : M) : S.q (k • x) = S.q x :=
  (congrArg S.moduli ((S.markingAction.orbit_fibres x (k • x)).mpr ⟨k, rfl⟩)).symm

private theorem action_image_open (k : K) {U : Set M} (hU : IsOpen U) :
    IsOpen ((fun x : M => k • x) '' U) := by
  have hEq : (fun x : M => k • x) '' U = (fun x : M => k⁻¹ • x) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change k⁻¹ • (k • y) ∈ U
      rwa [inv_smul_smul]
    · intro hx
      exact ⟨k⁻¹ • x, hx, smul_inv_smul k x⟩
  rw [hEq]
  exact hU.preimage (S.markingAction.continuous k⁻¹)

/-- The actual ordered-cut projection is open for the marked surface
topology. In particular the projected cut charts are Borel. -/
theorem isOpenMap_markedToReferenceOrderedCutCover :
    IsOpenMap (markedToReferenceOrderedCutCover S b) := by
  intro U hU
  let ρ := markedToReferenceOrderedCutCover S b
  have hρ : IsQuotientMap ρ := isQuotientMap_quot_mk
  apply hρ.isOpen_preimage.mp
  have he : ρ ⁻¹' (ρ '' U) = ⋃ j : J, (fun x : M => j • x) '' U := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨j, hj⟩ := (markedToReferenceOrderedCutCover_fibres S b y x).mp hyx
      exact mem_iUnion.mpr ⟨j, y, hy, hj⟩
    · intro hx
      obtain ⟨j, y, hy, hj⟩ := mem_iUnion.mp hx
      exact ⟨y, hy, (markedToReferenceOrderedCutCover_fibres S b y x).mpr ⟨j, hj⟩⟩
  rw [he]
  exact isOpen_iUnion fun j => action_image_open S j.val hU

/-- An original marked FN chart moved by a prescribed actual marking. -/
def referenceOrderedCutChart (i : ℕ) (k : K) : Set M :=
  (fun x : M => k • x) '' S.charts.domain i

/-- The original chart stabilizer transported with the marking and restricted
to the subgroup that fixes the ordered edges. -/
def referenceOrderedCutChartStabilizer (i : ℕ) (k : K) : Subgroup J :=
  (actualStabilizer S.referencePeripheral S.markingAction (S.charts.centre i)).comap
    (((MulAut.conj k⁻¹).toMonoidHom).comp (J).subtype)

theorem referenceOrderedCutChartStabilizer_finite (i : ℕ) (k : K) :
    Finite (referenceOrderedCutChartStabilizer S b i k) := by
  let L := actualStabilizer S.referencePeripheral S.markingAction (S.charts.centre i)
  let : Finite L := S.charts.stabilizer_finite i
  let f (j : referenceOrderedCutChartStabilizer S b i k) : L :=
    ⟨MulAut.conj k⁻¹ j.val.val, j.property⟩
  apply Finite.of_injective f
  intro x y h
  exact Subtype.ext (Subtype.ext ((MulAut.conj k⁻¹).injective (congrArg Subtype.val h)))

theorem referenceOrderedCutChart_open (i : ℕ) (k : K) : IsOpen (referenceOrderedCutChart S i k) :=
  action_image_open S k (S.charts.domain_open i)

private theorem translate_referenceOrderedCutChart (i : ℕ) (k : K) (j : J) :
    (fun x : M => j • x) '' referenceOrderedCutChart S i k =
      (fun x : M => k • x) '' ((fun x => (MulAut.conj k⁻¹ j.val) • x) '' S.charts.domain i) := by
  unfold referenceOrderedCutChart
  rw [image_image, image_image]
  congr 1
  funext x
  change j.val • (k • x) = k • ((k⁻¹ * j.val * (k⁻¹)⁻¹) • x)
  rw [← mul_smul, ← mul_smul]
  congr 1
  group

theorem referenceOrderedCutChart_invariant (i : ℕ) (k : K)
    (j : referenceOrderedCutChartStabilizer S b i k) :
    (fun x : M => j.val • x) '' referenceOrderedCutChart S i k = referenceOrderedCutChart S i k := by
  rw [translate_referenceOrderedCutChart]
  exact congrArg ((fun x : M => k • x) '' ·) (S.charts.invariant i ⟨_, j.property⟩)

theorem referenceOrderedCutChart_separated (i : ℕ) (k : K) (j : J)
    (hj : j ∉ referenceOrderedCutChartStabilizer S b i k) :
    Disjoint ((fun x : M => j • x) '' referenceOrderedCutChart S i k)
      (referenceOrderedCutChart S i k) := by
  rw [translate_referenceOrderedCutChart]
  exact disjoint_image_of_injective (MulAction.toPerm k).injective (S.charts.separated i _ hj)

theorem referenceOrderedCutChart_parent_image (i : ℕ) (k : K) :
    S.q '' referenceOrderedCutChart S i k = S.q '' S.charts.domain i := by
  rw [referenceOrderedCutChart, image_image]
  exact congrArg (fun f : M → G.Moduli g n (fun _ => 0) => f '' S.charts.domain i)
    (funext (source_preserves_forget S k))

/-- The translated charts actually cover the entire original marked space
and their images cover the ordered cut quotient. -/
theorem referenceOrderedCutChart_cover :
    (⋃ a : ℕ × K, markedToReferenceOrderedCutCover S b '' referenceOrderedCutChart S a.1 a.2) = univ := by
  apply eq_univ_iff_forall.mpr
  intro z
  induction z using Quotient.inductionOn with
  | _ x =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp (eq_univ_iff_forall.mp S.charts.cover (S.q x))
    obtain ⟨y, hy, he⟩ := hi
    have hEq : forgetMarking S.referencePeripheral y = forgetMarking S.referencePeripheral x :=
      S.moduli.injective he
    obtain ⟨k, hk⟩ := (S.markingAction.orbit_fibres y x).mp hEq
    exact mem_iUnion.mpr ⟨(i, k), x, ⟨y, hy, hk⟩, rfl⟩

end WP.V5.GenuineChildCut
