import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphTotalValue

/-! One may compare adjunction maps on the differentials of graph equations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "P" => Scheme.Modules.pullback
local notation "δ" => actualValuationAtlasDerivative
open Adjunction Sections WP.Geometry.SectionConormal.Comparison
open Opposite KaehlerDifferential

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}
variable {S : Type} [CommRing S]
    {p : Y ⟶ pt R} {q : X ⟶ pt S}
    (s : pt R ⟶ Y) (r : Y ⟶ X) (l : X ⟶ Y) (x : pt S ⟶ pt R) (t : pt S ⟶ X)
    {U V : X.Opens} {W : Y.Opens} {T : (pt R).Opens}

open WP.Geometry.ModuleHomSheaf.Pullback

local notation "L" => actualCanonicalModuleAtlasLine

variable [X.IsSeparated] [Y.IsSeparated]
    (F : ∀ z : X, ActualRelativeCanonicalModuleFrame q z)
    (G : ∀ z : Y, ActualRelativeCanonicalModuleFrame p z)
    (u : conormal s ≅ (P s).obj (L G)) (hu : Along G s u.hom)
    (v : conormal t ≅ (P t).obj (L F)) (hv : Along F t v.hom)
    (a : (P r).obj (L F) ≅ L G) (ha : Preserves F G r a.hom)

omit [Y.IsSeparated] in
theorem test_values [IsClosedImmersion t] [(L F).IsQuasicoherent] [Smooth q]
    (ht : t ≫ q = 𝟙 _) {M : (pt S).Modules} (d : M ⟶ (P t).obj (L F))
    (e : M ≅ (P t).obj (L F))
    (test : ∀ (y : pt S) {U : X.Opens} (_ : t y ∈ U) (hU : IsAffineOpen U)
        (j : U ≤ (F (t y)).originalOpen),
      ∃ (V : X.Opens) (h : V ≤ U), t y ∈ V ∧
      ∀ z : Γ(X,U), t.app U z = 0 → ∃ c : Γ(M,t ⁻¹ᵁ V),
        d.app (t ⁻¹ᵁ V) c = send t (𝟙 _) (t.preimage_mono h) (δ F hU j z) ∧
        e.hom.app (t ⁻¹ᵁ V) c = send t (𝟙 _) (t.preimage_mono h) (δ F hU j z)) :
    d = e.hom := by
  apply (cancel_epi e.inv).mp
  rw [Iso.inv_hom_id]
  apply send_ext
  intro O y
  let A := O ⊓ (F (t y.val)).originalOpen
  have hy : t y.val ∈ A := ⟨y.property, (F (t y.val)).originalOpen_mem⟩
  obtain ⟨_, ⟨U,hU,rfl⟩, hm, hw⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    hy A.isOpen
  have h₁ : U ≤ A := hw
  let j := h₁.trans inf_le_right
  obtain ⟨V,h,hv,hw⟩ := test y hm hU j
  refine ⟨U,h₁.trans inf_le_left,t ⁻¹ᵁ V,t.preimage_mono h,hv,?_⟩
  intro w
  let η := (Scheme.Modules.pullbackPushforwardAdjunction t).homEquiv (L F)
    ((P t).obj (L F)) (𝟙 _)
  obtain ⟨f,hf⟩ := onIdeal_surjective F t ht hU j (by infer_instance) (η.app U w)
  let z : Γ(X,U) := (inclusion t).app U f
  have hz : t.app U z = 0 := by
    have he := congrArg (fun r : ideal t ⟶ (Scheme.Modules.pushforward t).obj (unit _) =>
      r.app U f) (inclusion_evaluation t)
    exact he
  obtain ⟨c,hc,he⟩ := hw z hz
  have hη : η.app U (δ F hU j z) = η.app U w := hf
  have hb : send t (𝟙 _) (t.preimage_mono h) (δ F hU j z) =
      send t (𝟙 _) (t.preimage_mono h) w :=
    congrArg (openModuleRestriction ((P t).obj (L F)) (t.preimage_mono h)) hη
  rw [← Category.id_comp (e.inv ≫ d), ← post, ← hb, ← he]
  rw [← schemeHom_comp_apply,Iso.hom_inv_id_assoc,hc,he]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
