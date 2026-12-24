import Papers.WP.Proof.Combinatorics.CarrierFamily.PhysicalVolumes

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.CarrierFamily
open WP.External WP.V5.Stage1.CarrierCut WP.V5.Stage1.GraphLabels WP.Task2.CoefficientsWindows
open scoped BigOperators
variable {n r : ℕ} (D : MulticurveCutData n r)

/-- True finite cusp-assignment cardinal times the ORIGINAL actual cut-volume
kernel and parent normalization. No orbital/class identity is postulated. -/
def labeledFamilyCutVolume (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g : ℕ) (U : Finset (Fin D.components)) (x : Fin r → ℝ) : ℝ :=
  (Fintype.card (CuspAssignments n (cusps D U) (cusps D (outsideVertices D U))) : ℝ)*
    D.volumeProduct G x/cuspVolume G g n

lemma actual_family_term (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g : ℕ) (U : Finset (Fin D.components)) (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hs : ∀ v, Stable (D.genus v) (D.boundaryCount v)) :
    labeledGraphTerm P G g n (genera D (outsideVertices D U)) (slots D (outsideVertices D U))
      (cusps D (outsideVertices D U)) (lengths D (outsideVertices D U) x)
      (genera D U) (cusps D U) (slots D U) (lengths D U x)=labeledFamilyCutVolume D P G g U x := by
  have hTotal : (∑ i, cusps D U i)+(∑ i, cusps D (outsideVertices D U) i)=n := by
    have h := source_cusps D U
    exact_mod_cast (show (∑ i, ((cusps D U i) : ℤ))+
      (∑ i, ((cusps D (outsideVertices D U) i) : ℤ))=(n : ℤ) by omega)
  rw [labeled_term_eq_assignment_card _ _ _ _ _ _ _ _ _ _ _ _ hTotal,mul_assoc,
    full_volume_product_actual D P G U x hx hs]
  rfl

/-- Complete actual one/two/multiple-root cut dictionary. All arrays, labels,
physical slot lengths, stability and signed Euler/edge powers come from the
SAME D; no numerical allocation or desired coefficient formula is an input. -/
theorem actual_family_cut_coefficient_normalization (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g : ℕ) (U : Finset (Fin D.components))
    (hEuler : (∑ v, D.genus v)+r+1=g+D.components)
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U)
    (hs : ∀ v, Stable (D.genus v) (D.boundaryCount v))
    (hn : 1 ≤ n) (hParent : Stable g n) (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e) :
    labeledFamilyCutVolume D P G g U x=
      ((n : ℝ)*(2*Real.pi^2)^(((D.internalEdges U).card : ℤ)-(carrierSlots D U : ℤ)) /
        (∏ i, ((cusps D U i).factorial : ℝ))) *
      (∏ v ∈ U, wpVolume G (D.genus v) (D.boundaryCount v) (D.boundaryLengths x v) /
        (2*Real.pi^2)^(dimension (D.genus v) (D.boundaryCount v))) *
      ((∏ i, BoundaryGraph.boundaryCoefficient P G (genera D (outsideVertices D U) i)
        (slots D (outsideVertices D U) i) (lengths D (outsideVertices D U) x i)
        (cusps D (outsideVertices D U) i)) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  have he := actual_labeled_term_normalization P G g n (carrierSlots D U) (D.internalEdges U).card
    (outsideVertices D U).card U.card
    (genera D (outsideVertices D U)) (slots D (outsideVertices D U)) (cusps D (outsideVertices D U))
    (lengths D (outsideVertices D U) x) (genera D U) (cusps D U) (slots D U) (lengths D U x)
    hn hParent (outside_component_stable D U hs) (component_stable D U hs)
    (source_euler D U g hEuler hCover) (source_outside_slots D U hCover)
    (source_carrier_slots D U) (source_cusps D U)
  rw [actual_family_term D P G g U x hx hs,normalized_carrier_product_actual D P G U x hx hs] at he
  exact he

lemma carrier_factorial_product (U : Finset (Fin D.components)) :
    (∏ i, ((cusps D U i).factorial : ℝ))=∏ v ∈ U, ((cuspCount D v).factorial : ℝ) :=
  prod_dataOn D U (fun v => ((cuspCount D v).factorial : ℝ))

/-- Literal ordered-two-root formula, with both separate inherited factorials
and both original root volumes visible. It keeps the original outside kernel. -/
theorem actual_two_root_cut_coefficient_normalization (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g : ℕ) (c1 c2 : Fin D.components) (hne : c1 ≠ c2)
    (hEuler : (∑ v, D.genus v)+r+1=g+D.components)
    (hCover : ∀ e : Fin r,
      D.edgeVertex (e,0) ∈ ({c1,c2} : Finset (Fin D.components)) ∨
        D.edgeVertex (e,1) ∈ ({c1,c2} : Finset (Fin D.components)))
    (hs : ∀ v, Stable (D.genus v) (D.boundaryCount v))
    (hn : 1 ≤ n) (hParent : Stable g n) (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e) :
    labeledFamilyCutVolume D P G g {c1,c2} x=
      ((n : ℝ)*(2*Real.pi^2)^(((D.internalEdges {c1,c2}).card : ℤ)-(carrierSlots D {c1,c2} : ℤ)) /
        (((cuspCount D c1).factorial : ℝ)*((cuspCount D c2).factorial : ℝ))) *
      ((wpVolume G (D.genus c1) (D.boundaryCount c1) (D.boundaryLengths x c1) /
        (2*Real.pi^2)^(dimension (D.genus c1) (D.boundaryCount c1))) *
       (wpVolume G (D.genus c2) (D.boundaryCount c2) (D.boundaryLengths x c2) /
        (2*Real.pi^2)^(dimension (D.genus c2) (D.boundaryCount c2)))) *
      ((∏ i, BoundaryGraph.boundaryCoefficient P G (genera D (outsideVertices D {c1,c2}) i)
        (slots D (outsideVertices D {c1,c2}) i) (lengths D (outsideVertices D {c1,c2}) x i)
        (cusps D (outsideVertices D {c1,c2}) i)) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  classical
  simpa only [carrier_factorial_product,Finset.prod_pair hne] using
    actual_family_cut_coefficient_normalization D P G g {c1,c2} hEuler hCover hs hn hParent x hx

end WP.V5.Stage1.CarrierFamily
