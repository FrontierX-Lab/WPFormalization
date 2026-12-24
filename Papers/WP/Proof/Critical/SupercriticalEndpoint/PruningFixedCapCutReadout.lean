import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapLabelledCoordinate
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutNumericTest

/-! The embedded-group weight at an actual reindexed cap is exactly its
value in cusp-first coordinates on that same physical native surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient

universe u v w

local notation "CoreGroup" => {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}

private theorem marked_child_group_conjugacy
    {Q : QuotientSurface.{0}} {Γ Δ : SurfaceGroup}
    (C : CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} Q) Γ)
    (E : CoreCoordinateRealization Q Δ) :
    Γ.val.group.map (MulAut.conj (E.coordinate⁻¹ * C.coordinate)).toMonoidHom = Δ.val.group := by
  let p := C.coordinate
  let q := E.coordinate
  have hGroup : Γ.val.group.map (MulAut.conj p).toMonoidHom =
      Δ.val.group.map (MulAut.conj q).toMonoidHom := by
    apply Subgroup.map_injective pslToIsometryHom_injective
    exact C.group_eq.symm.trans E.group_eq
  have hMap := congrArg (fun K : Subgroup PSL2 => K.map (MulAut.conj q⁻¹).toMonoidHom) hGroup
  rw [Subgroup.map_map,Subgroup.map_map] at hMap
  have hP : (MulAut.conj q⁻¹).toMonoidHom.comp (MulAut.conj p).toMonoidHom =
      (MulAut.conj (q⁻¹ * p)).toMonoidHom := by
    ext g
    change q⁻¹ * (p*g*p⁻¹) * (q⁻¹)⁻¹ = (q⁻¹*p)*g*(q⁻¹*p)⁻¹
    group
  have hQ : (MulAut.conj q⁻¹).toMonoidHom.comp (MulAut.conj q).toMonoidHom =
      MonoidHom.id PSL2 := by
    ext g
    change q⁻¹ * (q*g*q⁻¹) * (q⁻¹)⁻¹ = g
    group
  rwa [hP,hQ,Subgroup.map_id] at hMap

/-- A cap occurring on the genuine labelled cut can be put in the original
cusp-first slice without changing the value of an intrinsic test. -/
theorem exists_cusp_first_marked_child_with_numeric_readout
    (S : ClassicalBorderedSlices W) (f : CoreGroup → ℝ≥0∞)
    (hf : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group → f Γ = f Δ)
    {g n k : ℕ} (st : Stable g n) (st' : Stable 0 k) (hg : g = 0)
    (U : Fin n → ℝ) (V : Fin k → ℝ) (hU : ∀ i, 0 ≤ U i)
    (e : Fin k ≃ Fin n) (he : U ∘ e = V)
    (Q : QuotientSurface.{0})
    (ρ : MarkedRepresentation (W.typeData g n st).referencePeripheral U)
    (C : CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} Q) (markedImage ρ)) :
    ∃ τ : MarkedRepresentation (W.typeData 0 k st').referencePeripheral V,
      ∃ _ : CoreCoordinateRealization Q (markedImage τ),
        f (representedCoreGroup _ _ ρ) = f (representedCoreGroup _ _ τ) := by
  subst g
  have hn : n = k := by simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  subst n
  subst V
  obtain ⟨_,_,hForward⟩ :=
    exists_wp_boundary_relabelling_with_native_child_coordinates W S 0 k st U hU e
  obtain ⟨τ,E,_⟩ := hForward Q ρ C
  let ref := (W.typeData 0 k st).referencePeripheral
  exact ⟨τ,E,hf (representedCoreGroup ref U ρ) (representedCoreGroup ref (U ∘ e) τ)
    (E.coordinate⁻¹ * C.coordinate) (marked_child_group_conjugacy C E)⟩

end WP.V5.Stage1.PruningAttachment
