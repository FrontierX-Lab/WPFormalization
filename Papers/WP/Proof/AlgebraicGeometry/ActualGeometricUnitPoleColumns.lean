import Papers.WP.Proof.AlgebraicGeometry.ActualExclusivePoleCech
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections
import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleCech
import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleColumnSelection
import Papers.WP.Proof.AlgebraicGeometry.ActualStructureAugmentedCechCartesian

/-! Unit simple poles on the original punctured affine charts. -/

noncomputable section

namespace WP.AlgebraicGeometry.MarkedCurves

section ExclusiveSimplePoleColumns

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory Opposite
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of R)) {m : ℕ} (U : Fin m → X.Opens)
  (B : X.Opens) (t : ∀ i, Γ(X, U i)) (hbasic : ∀ i, X.basicOpen (t i) = U i ⊓ B)

private abbrev M := (affineGroundModuleSheafFunctor q).obj (SheafOfModules.unit X.ringCatSheaf)
private abbrev P := ActualExclusivePoleParts (M q) U B
private abbrev r (i : Fin m) : Γ(X, U i) ⟶ Γ(X, U i ⊓ B) := actualPoleRestrict inf_le_left

include hbasic in
private theorem poleIsUnit (i : Fin m) : IsUnit (r U B i (t i)) := by
  change IsUnit (actualPoleRestrict (show U i ⊓ B ≤ U i from inf_le_left) (t i))
  rw [← actualPoleRestrict_comp (hbasic i).ge (X.basicOpen_le (t i))]
  exact (X.toRingedSpace.isUnit_res_basicOpen (t i)).map (actualPoleRestrict (hbasic i).ge).hom

private abbrev inversePole (i : Fin m) : (M q).obj.obj (op (U i ⊓ B)) :=
  (↑(poleIsUnit U B t hbasic i).unit⁻¹ : Γ(X, U i ⊓ B))

/-- A vector of ground coefficients gives simultaneous simple principal parts. -/
def actualSimplePoleMap : (Fin m → R) →ₗ[R] P q U B where
  toFun v i := v i • inversePole q U B t hbasic i
  map_add' v w := funext fun i => add_smul (v i) (w i) _
  map_smul' a v := funext fun i => mul_smul a (v i) _

/-- One original unit pole per open, with zero coefficients on the other opens. -/
def actualSimplePoleColumn (j : Fin m) : P q U B :=
  actualSimplePoleMap q U B t hbasic (Pi.basisFun R (Fin m) j)

set_option maxHeartbeats 850000 in
-- The module scalar is the restriction of the original base function on the same chart.
/-- Multiplying the punctured expression by the local equation gives the regular
constant section with exactly the selected value. -/
theorem actualSimplePoleMap_clears (v : Fin m → R) (i : Fin m) :
    r U B i (t i) * (show Γ(X, U i ⊓ B) from actualSimplePoleMap q U B t hbasic v i) =
      r U B i (affineGroundConstants q (U i) (v i)) := by
  have hs := affineGroundModuleSheafFunctor_smul q (SheafOfModules.unit X.ringCatSheaf)
    (U i ⊓ B) (v i) (inversePole q U B t hbasic i)
  let a := (poleIsUnit U B t hbasic i).unit
  have he : (show Γ(X, U i ⊓ B) from actualSimplePoleMap q U B t hbasic v i) =
      affineGroundConstants q (U i ⊓ B) (v i) * (↑a⁻¹ : Γ(X, U i ⊓ B)) := hs
  have hr : r U B i (affineGroundConstants q (U i) (v i)) =
      affineGroundConstants q (U i ⊓ B) (v i) :=
    ConcreteCategory.congr_hom (affineGroundConstants_restrict q inf_le_left) _
  rw [he, hr, mul_left_comm, (poleIsUnit U B t hbasic i).mul_val_inv, mul_one]

/-- Every selected submatrix over the original coefficient ring gives simple poles.
No scalar from the extension is involved in the resulting directions. -/
theorem actualSimplePoleColumn_selected_simple {g : ℕ} (j : Fin g ↪ Fin m)
    (v : Fin g → R) (i : Fin m) :
    ∃ a : Γ(X, U i), r U B i (t i) *
      (show Γ(X, U i ⊓ B) from
        actualPoleColumnMap (R := R) (actualSimplePoleColumn q U B t hbasic) j v i) =
        r U B i a := by
  let A := actualPoleColumnMap (R := R) (Pi.basisFun R (Fin m)) j
  have he : actualPoleColumnMap (R := R) (actualSimplePoleColumn q U B t hbasic) j =
      (actualSimplePoleMap q U B t hbasic).comp A := by
    apply (Pi.basisFun R (Fin g)).ext
    intro k
    simp only [A, actualPoleColumnMap, LinearMap.comp_apply, Module.Basis.constr_basis]
    rfl
  rw [he]
  exact ⟨_, actualSimplePoleMap_clears q U B t hbasic (A v) i⟩

end ExclusiveSimplePoleColumns

section ExclusivePoleCartesian

/-! Base change of the original exclusive principal parts on their actual punctured opens. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.ModuleHomSheaf.UnitPullback

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
  (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  {m : ℕ} (U : Fin m → X.Opens) (B : X.Opens)
  (hOff : ∀ i j, i ≠ j → U i ⊓ U j ≤ B)

private abbrev unit (Z : Scheme.{0}) := SheafOfModules.unit Z.ringCatSheaf
private abbrev M₂ := (affineGroundModuleSheafFunctor q).obj (unit X)
private abbrev P₂ := ActualExclusivePoleParts (M₂ q) U B
private abbrev V (i : Fin m) := g ⁻¹ᵁ U i
private abbrev W (s : Fin 2 → Fin m) := ⨅ j, U (s j)

include hOff in
theorem actualExclusivePolePullback_off (i j : Fin m) (h : i ≠ j) :
    V g U i ⊓ V g U j ≤ g ⁻¹ᵁ B := by
  rw [V, V, ← Scheme.Hom.preimage_inf]
  exact g.preimage_mono (hOff i j h)

/-- Only the original punctured opens are used for the scalar map. -/
def actualExclusivePolePullback (z : P₂ q U B) :
    ActualExclusivePoleParts ((affineGroundModuleSheafFunctor p).obj (unit Y))
      (V g U) (g ⁻¹ᵁ B) :=
  fun i => g.appLE (U i ⊓ B) (V g U i ⊓ g ⁻¹ᵁ B)
    (by rw [Scheme.Hom.preimage_inf]) (z i)

include hOff in
private theorem pair_off (s : {s : Fin 2 → Fin m // StrictMono s}) : W U s.val ≤ B :=
  (le_inf (iInf_le (fun l => U (s.val l)) 0) (iInf_le (fun l => U (s.val l)) 1)).trans
    (hOff _ _ (s.property (show (0 : Fin 2) < 1 by decide)).ne)

private theorem ordered_pole_readout (z : P₂ q U B)
    (s : {s : Fin 2 → Fin m // StrictMono s}) :
    (actualExclusivePoleOrderedCycle (M₂ q) U B hOff z).val s =
      actualPoleRestrict (le_inf (iInf_le (fun l => U (s.val l)) 1) (pair_off U B hOff s))
          (show Γ(X, U (s.val 1) ⊓ B) from z (s.val 1)) -
      actualPoleRestrict (le_inf (iInf_le (fun l => U (s.val l)) 0) (pair_off U B hOff s))
          (show Γ(X, U (s.val 0) ⊓ B) from z (s.val 0)) := by
  change (actualFiniteOrderedCechOneCyclesEquiv (M₂ q) U
    (actualExclusivePoleCocycle (M₂ q) U B hOff z)).val s = _
  rw [actualFiniteOrderedCechOneCyclesEquiv_apply]
  exact actualExclusivePoleCocycle_restrict (M₂ q) U B hOff z _ _
    (iInf_le (fun l => U (s.val l)) 0) (iInf_le (fun l => U (s.val l)) 1)
    (pair_off U B hOff s)

private theorem restriction_natural {A D : X.Opens} {A' D' : Y.Opens}
    (i : D ≤ A) (j : D' ≤ A') (a : A' ≤ g ⁻¹ᵁ A) (d : D' ≤ g ⁻¹ᵁ D) (z : Γ(X, A)) :
    g.appLE D D' d (actualPoleRestrict i z) = actualPoleRestrict j (g.appLE A A' a z) := by
  change (X.presheaf.map (homOfLE i).op ≫ g.appLE D D' d) z =
    (g.appLE A A' a ≫ Y.presheaf.map (homOfLE j).op) z
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

variable [X.IsSeparated] (hAff : ∀ i, IsAffineOpen (U i))

set_option maxHeartbeats 1500000 in
-- Compare the two actual ordered tuple intersections before evaluating their local sections.
/-- Pulling the exclusive ordered cocycle to a fibre agrees exactly with pulling the
local principal parts there first and taking the new ordered cocycle. -/
theorem actualExclusivePoleOrderedCycle_cartesian (z : P₂ q U B) :
    actualStructureAugmentedCechCartesianEquiv q U hAff H 2
      ((1 : K) ⊗ₜ[R] (actualExclusivePoleOrderedCycle (M₂ q) U B hOff z).val) =
      (actualExclusivePoleOrderedCycle ((affineGroundModuleSheafFunctor p).obj (unit Y))
        (V g U) (g ⁻¹ᵁ B) (actualExclusivePolePullback_off g U B hOff)
        (actualExclusivePolePullback q p g U B z)).val := by
  funext s
  let A := W U s.val
  let D := W (V g U) s.val
  have hAD : g ⁻¹ᵁ A = D := by
    apply Opens.ext
    change (((Opens.map g.base).obj (⨅ j, U (s.val j)) : Y.Opens) : Set Y) =
      ((⨅ j, g ⁻¹ᵁ U (s.val j)) : Y.Opens)
    rw [Opens.map_coe, Opens.coe_iInf, Opens.coe_iInf, Set.preimage_iInter]
    rfl
  let a := (actualExclusivePoleOrderedCycle (M₂ q) U B hOff z).val
  have hread : actualStructureAugmentedCechCartesianEquiv q U hAff H 2
      ((1 : K) ⊗ₜ[R] a) s = g.appLE A D hAD.ge (a s) := by
    change actualGroundPullbackOrderedCechTensor q p g H.w (unit X) (unit Y)
      (unitPullbackIso g).hom U 1 ((1 : K) ⊗ₜ[R] a) s = _
    rw [actualGroundPullbackOrderedCechTensor_tmul]
    change ((affineGroundModuleSheafFunctor p).obj (unit Y)).obj.map (eqToHom hAD.symm).op
        (actualGroundPullbackSectionTensor q p g H.w (unit X) (unit Y)
          (unitPullbackIso g).hom A ((1 : K) ⊗ₜ[R] a s)) = _
    rw [actualGroundPullbackSectionTensor_tmul, one_smul, actualGroundPullbackUnitSection_eq]
    rfl
  rw [hread]
  dsimp only [a]
  rw [ordered_pole_readout q U B hOff z s, map_sub,
    ordered_pole_readout p (V g U) (g ⁻¹ᵁ B) (actualExclusivePolePullback_off g U B hOff)]
  exact congrArg₂ (· - ·) (restriction_natural g _ _ _ hAD.ge _)
    (restriction_natural g _ _ _ hAD.ge _)

end ExclusivePoleCartesian

section GeometricPoleResidueClearing

/-! The residue coefficients in a combination of the original unit pole columns. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry CategoryTheory Opposite
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

variable {R K : Type} [CommRing R] [Field K] {X Y : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (h : Y ⟶ X)
  {m : ℕ} (U : Fin m → X.Opens) (B : X.Opens)
  (t : ∀ j, Γ(X, U j)) (hbasic : ∀ j, X.basicOpen (t j) = U j ⊓ B)

private abbrev V₃ (i : Fin m) := h ⁻¹ᵁ U i
private abbrev W₃ (i : Fin m) := V₃ h U i ⊓ h ⁻¹ᵁ B
private abbrev r₃ (i : Fin m) : Γ(Y, V₃ h U i) ⟶ Γ(Y, W₃ h U B i) :=
  actualPoleRestrict inf_le_left
private abbrev T (i : Fin m) := h.app (U i) (t i)
private abbrev e (j : Fin m) := actualExclusivePolePullback q p h U B
  (actualSimplePoleColumn q U B t hbasic j)

include hbasic in
theorem actualPulledPoleEquation_basicOpen (i : Fin m) :
    Y.basicOpen (T h U t i) = W₃ h U B i := by
  exact (Scheme.preimage_basicOpen h (t i)).symm.trans
    ((congrArg (fun A => h ⁻¹ᵁ A) (hbasic i)).trans h.preimage_inf)

private theorem clear_unit_part (j i : Fin m) :
    r₃ h U B i (T h U t i) * (show Γ(Y, W₃ h U B i) from e q p h U B t hbasic j i) =
      if i = j then 1 else 0 := by
  let L := h.appLE (U i ⊓ B) (W₃ h U B i)
    (by rw [Scheme.Hom.preimage_inf])
  have hres : r₃ h U B i (T h U t i) =
      L (actualPoleRestrict inf_le_left (t i)) := by
    change (h.app (U i) ≫ Y.presheaf.map
      (homOfLE (show W₃ h U B i ≤ V₃ h U i from inf_le_left)).op) (t i) =
      (X.presheaf.map (homOfLE (show U i ⊓ B ≤ U i from inf_le_left)).op ≫ L) (t i)
    dsimp only [L]
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  change r₃ h U B i (T h U t i) * L (actualSimplePoleColumn q U B t hbasic j i) = _
  rw [hres, ← map_mul, actualSimplePoleColumn, actualSimplePoleMap_clears]
  by_cases hij : i = j
  · subst j
    simp [Pi.basisFun_apply]
  · simp [Pi.basisFun_apply, hij]

set_option maxHeartbeats 1000000 in
-- Read the scalar action on the geometric structure module as a ring multiplication.
/-- After multiplication by the pulled-back local equation, the row is the prescribed
constant on the corresponding punctured chart. The coefficients can be in any field. -/
theorem actualGeometricPoleRow_clears (α : Fin m → K) (i : Fin m) :
    r₃ h U B i (T h U t i) *
        (show Γ(Y, W₃ h U B i) from (∑ j, α j • e q p h U B t hbasic j) i) =
      r₃ h U B i (affineGroundConstants p (V₃ h U i) (α i)) := by
  have hsmul (j : Fin m) :
      (show Γ(Y, W₃ h U B i) from (α j • e q p h U B t hbasic j) i) =
        affineGroundConstants p (W₃ h U B i) (α j) *
          (show Γ(Y, W₃ h U B i) from e q p h U B t hbasic j i) :=
    affineGroundModuleSheafFunctor_smul p (SheafOfModules.unit Y.ringCatSheaf)
      (W₃ h U B i) (α j) (e q p h U B t hbasic j i)
  have hres : r₃ h U B i (affineGroundConstants p (V₃ h U i) (α i)) =
      affineGroundConstants p (W₃ h U B i) (α i) :=
    ConcreteCategory.congr_hom (affineGroundConstants_restrict p inf_le_left) _
  have clear (j : Fin m) :
      r₃ h U B i (T h U t i) *
        (show Γ(Y, W₃ h U B i) from (α j • e q p h U B t hbasic j) i) =
      affineGroundConstants p (W₃ h U B i) (α j) * (if i = j then 1 else 0) := by
    let a := r₃ h U B i (T h U t i)
    let c := affineGroundConstants p (W₃ h U B i) (α j)
    let z : Γ(Y, W₃ h U B i) := e q p h U B t hbasic j i
    exact (congrArg (fun u => a * u) (hsmul j)).trans ((mul_left_comm a c z).trans
      (congrArg (fun u => c * u) (clear_unit_part q p h U B t hbasic j i)))
  rw [Finset.sum_apply, Finset.mul_sum, hres, Finset.sum_eq_single i]
  · exact (clear i).trans (by rw [ite_eq_left rfl, mul_one])
  · intro j _ hji
    exact (clear j).trans (by rw [ite_eq_right (Ne.symm hji), mul_zero])
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end GeometricPoleResidueClearing

end WP.AlgebraicGeometry.MarkedCurves
