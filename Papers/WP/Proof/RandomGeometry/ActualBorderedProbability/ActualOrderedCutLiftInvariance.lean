import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutDescriptorBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes

/-! Two coherent lifts of the same original PSL action give the same
labelled ordered cut catalogue. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Local.WordMinimum
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

variable (Γ : CofiniteSurfaceGroup) {n r : ℕ} (P : PeripheralSystem Γ.val n)
  (l k : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  [DiscreteTopology k.group] [IsCancelSMul k.group ℍ]

def originalLiftCutData
    (m : SL2Lift (Deck Γ.val)) [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
    (a : Fin r → PSLAxis Γ.val) (ha : IsSimpleCut Γ.val a) : MulticurveCutData n r :=
  let H := prescribedNativeTuple_simple_disjoint Γ.val m a ha
  cutData m.group (prescribedNativeTuple Γ.val m a) H.1 H.2.1 H.2.2
    (actual_reference_native_finite_area Γ m) (peripheralCuspClassEquiv Γ.val m P)

/-- The same physical PSL axes and cusp generators give isomorphic
catalogues in any two coherent matrix lifts of the actual surface. -/
theorem actual_ordered_cut_isomorphism_of_coherent_lifts
    (a : Fin r → PSLAxis Γ.val) (ha : IsSimpleCut Γ.val a) :
    Nonempty ((originalLiftCutData Γ P l a ha).Isomorphism
      (originalLiftCutData Γ P k a ha)) := by
  refine nonempty_original_native_cut_isomorphism_of_marking Γ.val Γ.val a a ha ha l k
    (actual_reference_native_finite_area Γ l) (actual_reference_native_finite_area Γ k)
    (peripheralCuspClassEquiv Γ.val l P) (peripheralCuspClassEquiv Γ.val k P)
    (MulEquiv.refl _) (fun _ => rfl) Γ.property.2 (Homeomorph.refl ℍ)
    isotopicToIdentity_refl (fun _ _ => rfl) ?_
  intro j
  let p := WP.V5.Local.CoreEndsDictionary.peripheralPrimitive Γ.val l P j
  let q := WP.V5.Local.CoreEndsDictionary.peripheralPrimitive Γ.val k P j
  have hp : l.equivalence p.val = P.generator j := l.equivalence.apply_symm_apply _
  have hq : k.equivalence q.val = P.generator j := k.equivalence.apply_symm_apply _
  refine ⟨p,q,1,rfl,rfl,?_,?_⟩
  · simpa only [hp] using P.parabolic j
  · change l.equivalence p.val = 1 * k.equivalence q.val * 1⁻¹
    rw [hp,hq]
    simp

/-- A change of representatives of the same ordered native tuple leaves
its actual labelled cut data unchanged. -/
theorem actual_native_cutData_eq_of_tuple {Δ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (β : Fin n ≃ ParabolicCuspClass Δ) (κ ν : Fin r → Classes.Primitive Δ)
    (hi : Injective κ) (hi' : Injective ν)
    (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
      (Ico 0 (Classes.length Δ (κ i))))
    (hs' : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (ν i)).axis)
      (Ico 0 (Classes.length Δ (ν i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (hd' : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (ν i)) (Classes.trace Δ (ν j)))
    (h : κ = ν) : cutData Δ κ hi hs hd hf β = cutData Δ ν hi' hs' hd' hf β := by
  subst ν
  rfl

/-- An arbitrary actual native ordered tuple gives the same cut on a
second coherent lift after reading its original PSL axes. -/
theorem actual_ordered_tuple_cut_isomorphism_of_coherent_lifts
    (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
    (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j))) :
    let a := nativeReferencePSLAxis Γ.val l ∘ κ
    let ha := nativeReferencePSLAxes_simple Γ.val l κ hs hd
    Nonempty ((cutData l.group κ hi hs hd (actual_reference_native_finite_area Γ l)
      (peripheralCuspClassEquiv Γ.val l P)).Isomorphism (originalLiftCutData Γ P k a ha)) := by
  intro a ha
  let H := prescribedNativeTuple_simple_disjoint Γ.val l a ha
  have e := prescribedNativeTuple_nativeReferencePSLAxis Γ.val l κ
  have hd₀ := actual_native_cutData_eq_of_tuple (actual_reference_native_finite_area Γ l)
    (peripheralCuspClassEquiv Γ.val l P) (prescribedNativeTuple Γ.val l a) κ
    H.1 hi H.2.1 hs H.2.2 hd e
  rw [←hd₀]
  exact actual_ordered_cut_isomorphism_of_coherent_lifts Γ P l k a ha

end WP.V5.GenuineChildCut
