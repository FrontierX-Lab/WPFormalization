import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualSignedMarkedCuspAtlas
import Papers.WP.Proof.Local.WeilPetersson.ActualMarkedCofiniteSourceGenus
import Papers.WP.Proof.Geometry.ActualOrderedCoarseSingleton
import Papers.WP.Proof.Topology.StableCutDataIsoClasses

/-! An ordered genuine multicurve on the selected complete marked
surface gives its literal stable labelled cut record and orbit class. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking WP.Combinatorics.StableCutData
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.MarkedReference WP.V5.Local.WPSource WP.V5.Local.CutTree WP.V5.Local.WordMinimum
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut CompleteFiniteType

variable {R : CofiniteSurfaceGroup} {g n r : ℕ} {P : PeripheralSystem R.val n}
  (ρ : FN.MarkedRepresentation P) (C : LabelledCuspGeometry (FN.markedImage ρ) n)

local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local notation "Γ" => cofiniteMarkedImage ρ
local notation "Γ₀" => FN.markedImage ρ
local notation "Δ" => C.lift.group
local notation "hf" => actual_reference_native_finite_area Γ C.lift
local notation "β" => peripheralCuspClassEquiv Γ₀ C.lift C.peripheral

local notation "Simple " c => InjOn (OrbitSurface.projection Δ ∘
  (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c))

/-- The native ordered cuts of the actual selected surface retain the
original cusp labels, stability, connectedness and Euler data. -/
def actualMarkedOrderedCut
    (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ) (hs : ∀ i, Simple (κ i))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (D : ReferencePants R P g) : Raw g n r := by
  let E := cutData Δ κ hi hs hd hf β
  have hEuler := cut_euler Δ κ hi hs hd hf β
  have hGenus : geometricGenus Δ hf = g := actual_marked_cofiniteQuotientSource_genus D ρ C
  change _ = geometricGenus Δ hf + _ at hEuler
  rw [hGenus] at hEuler
  exact ⟨E,native_marked_vertex_stable Δ κ hi hs hd hf β,
    cut_connected Δ κ hi hs hd hf β,hEuler⟩

private theorem singleton_cutData_eq_of_tuple_eq
    (κ η : Fin 1 → Classes.Primitive Δ)
    (hi : Injective κ) (hi' : Injective η) (hs : ∀ i, Simple (κ i)) (hs' : ∀ i, Simple (η i))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (hd' : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (η i)) (Classes.trace Δ (η j)))
    (h : κ = η) : cutData Δ κ hi hs hd hf β = cutData Δ η hi' hs' hd' hf β := by
  subst η
  rfl

private theorem singleton_cutData_eq_prescribed_tuple
    (c : Classes.Primitive Δ) (b : PSLAxis Γ₀)
    (hb : IsSimpleCut Γ₀ (fun _ : Fin 1 => b))
    (h : Classes.classOf Δ (nativePrimitiveAxis Γ₀ C.lift b) = c)
    (hi : Injective (fun _ : Fin 1 => c)) (hs : ∀ _ : Fin 1, Simple c)
    (hd : ∀ i j : Fin 1, i ≠ j → Disjoint (Classes.trace Δ c) (Classes.trace Δ c)) :
    originalSingletonCutData (R := Γ) C.peripheral C.lift b hb =
      cutData Δ (fun _ : Fin 1 => c) hi hs hd hf β := by
  unfold originalSingletonCutData
  dsimp only
  apply singleton_cutData_eq_of_tuple_eq
  exact funext fun _ => h

set_option maxHeartbeats 800000 in
-- The full ordered native cut and its singleton have dependent physical catalogues.
/-- Every returned planar label agrees with the original multicurve's
physical coarsening at the indicated waist. -/
theorem actual_marked_ordered_cut_planarSide
    (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ) (hs : ∀ i, Simple (κ i))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (D : ReferencePants R P g) (hg : 0 < g)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hC : ∀ j, C.peripheral.generator j = (markedImagePeripheral ρ).generator j ∨
      C.peripheral.generator j = ((markedImagePeripheral ρ).generator j)⁻¹)
    (i : Fin r) (S : Finset (Fin n)) :
    actualCofiniteCurvePlanarSide (g := g) l ρ C (κ i) = some S ↔
      (actualMarkedOrderedCut ρ C κ hi hs hd D).val.PlanarSide i S := by
  let K : Fin 1 → Classes.Primitive Δ := fun _ => κ i
  have hi₁ : Injective K := fun _ _ _ => Subsingleton.elim _ _
  have hs₁ (j : Fin 1) : Simple (K j) := hs i
  have hd₁ (j k : Fin 1) (he : j ≠ k) :
      Disjoint (Classes.trace Δ (K j)) (Classes.trace Δ (K k)) :=
    (he (Subsingleton.elim j k)).elim
  have hNative : (actualMarkedOrderedCut ρ C κ hi hs hd D).val.PlanarSide i S ↔
      (cutData Δ K hi₁ hs₁ hd₁ hf β).PlanarSide 0 S :=
    native_singleton_planar_side_iff Δ κ hi hs hd hf β i S
  have hPlanar := actual_cofinite_curve_planarSide_signed_literal l D ρ C hC (κ i) S
  constructor
  · intro h
    obtain ⟨_,b,hb,hClass,hCut⟩ := hPlanar.mp h
    apply hNative.mpr
    rwa [singleton_cutData_eq_prescribed_tuple ρ C (κ i) b hb hClass hi₁ hs₁ hd₁] at hCut
  · intro hCut
    let b := nativeReferencePSLAxis Γ₀ C.lift (κ i)
    have hb : IsSimpleCut Γ₀ (fun _ : Fin 1 => b) :=
      nativeReferencePSLAxes_simple Γ₀ C.lift K hs₁ hd₁
    have hClass : Classes.classOf Δ (nativePrimitiveAxis Γ₀ C.lift b) = κ i :=
      congrFun (prescribedNativeTuple_nativeReferencePSLAxis Γ₀ C.lift K) 0
    refine hPlanar.mpr ⟨hg,b,hb,hClass,?_⟩
    rw [singleton_cutData_eq_prescribed_tuple ρ C (κ i) b hb hClass hi₁ hs₁ hd₁]
    exact hNative.mp hCut

end WP.V5.GenuineChildCut
