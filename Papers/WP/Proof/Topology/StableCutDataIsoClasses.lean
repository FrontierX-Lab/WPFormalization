import Papers.WP.Proof.Topology.StableCutDataEncoding

noncomputable section
open scoped BigOperators

namespace WP.Combinatorics.StableCutData

open WP.External Finset
variable {g n r : ℕ}

theorem isomorphism_preserves_valid (D E : MulticurveCutData n r) (I : D.Isomorphism E)
    (h : Valid g D) : Valid g E := by
  have hs (c : Fin E.components) : WP.Stable (E.genus c) (E.boundaryCount c) := by
    rw [← I.symm.genus_eq c, I.symm.boundaryCount_eq c]
    exact h.1 (I.vertexEquiv.symm c)
  have hc := I.connectedWithin univ h.2.1
  have hu : I.vertices univ = univ := by
    ext c
    simp [MulticurveCutData.Isomorphism.vertices]
  rw [hu] at hc
  have hq : D.components = E.components := by
    simpa only [Fintype.card_fin] using Fintype.card_congr I.vertexEquiv
  have hg : (∑ c : Fin E.components, E.genus c) = ∑ c : Fin D.components, D.genus c := by
    calc
      _ = ∑ c : Fin D.components, E.genus (I.vertexEquiv c) :=
        (Equiv.sum_comp I.vertexEquiv E.genus).symm
      _ = _ := sum_congr rfl (fun c _ => I.genus_eq c)
  refine ⟨hs, hc, ?_⟩
  rw [hg]
  have he := h.2.2
  omega

theorem valid_isomorphism_iff (D E : MulticurveCutData n r) (I : D.Isomorphism E) :
    Valid g D ↔ Valid g E :=
  ⟨isomorphism_preserves_valid D E I, isomorphism_preserves_valid E D I.symm⟩

/-- Only the ORIGINAL isomorphism: cusp/edge labels fixed, vertex relabelling and flips allowed. -/
def rawSetoid (g n r : ℕ) : Setoid (Raw g n r) where
  r a b := Nonempty (a.val.Isomorphism b.val)
  iseqv := ⟨fun a => ⟨MulticurveCutData.Isomorphism.refl a.val⟩,
    fun {_a _b} ⟨I⟩ => ⟨I.symm⟩, fun {_a _b _c} ⟨I⟩ ⟨J⟩ => ⟨I.trans J⟩⟩

def codeSetoid (g n r : ℕ) : Setoid (Code g n r) where
  r a b := Nonempty ((decode a.val).Isomorphism (decode b.val))
  iseqv := ⟨fun a => ⟨MulticurveCutData.Isomorphism.refl (decode a.val)⟩,
    fun {_a _b} ⟨I⟩ => ⟨I.symm⟩, fun {_a _b _c} ⟨I⟩ ⟨J⟩ => ⟨I.trans J⟩⟩

def RawClasses (g n r : ℕ) := Quotient (rawSetoid g n r)

def CodeClasses (g n r : ℕ) := Quotient (codeSetoid g n r)

theorem rawClass_eq_iff (a b : Raw g n r) :
    Quotient.mk (rawSetoid g n r) a = Quotient.mk (rawSetoid g n r) b ↔
      Nonempty (a.val.Isomorphism b.val) := Quotient.eq

theorem codeClass_eq_iff (a b : Code g n r) :
    Quotient.mk (codeSetoid g n r) a = Quotient.mk (codeSetoid g n r) b ↔
      Nonempty ((decode a.val).Isomorphism (decode b.val)) := Quotient.eq

/-- Exact correspondence of the whole isomorphism quotients, not mapping-class orbits. -/
def classEquiv (g n r : ℕ) : RawClasses g n r ≃ CodeClasses g n r where
  toFun := Quotient.map encode (by
    intro a b h
    change Nonempty (a.val.Isomorphism b.val) at h
    change Nonempty ((decode (encode a).val).Isomorphism (decode (encode b).val))
    simpa only [encode, decode_encodeBounded] using h)
  invFun := Quotient.map decodeRaw (fun _ _ h => h)
  left_inv q := Quotient.inductionOn q (fun a => by
    change Quotient.mk (rawSetoid g n r) (decodeRaw (encode a)) =
      Quotient.mk (rawSetoid g n r) a
    rw [decode_encode])
  right_inv q := Quotient.inductionOn q (fun a => by
    change Quotient.mk (codeSetoid g n r) (encode (decodeRaw a)) =
      Quotient.mk (codeSetoid g n r) a
    rw [encode_decode])

theorem classEquiv_mk (a : Raw g n r) :
    classEquiv g n r (Quotient.mk (rawSetoid g n r) a) =
      Quotient.mk (codeSetoid g n r) (encode a) := rfl

theorem classEquiv_symm_mk (a : Code g n r) :
    (classEquiv g n r).symm (Quotient.mk (codeSetoid g n r) a) =
      Quotient.mk (rawSetoid g n r) (decodeRaw a) := rfl

theorem rawClasses_finite (g n r : ℕ) : Finite (RawClasses g n r) := by
  unfold RawClasses
  infer_instance

attribute [instance] rawClasses_finite

theorem codeClasses_finite (g n r : ℕ) : Finite (CodeClasses g n r) := by
  unfold CodeClasses
  infer_instance

attribute [instance] codeClasses_finite

end WP.Combinatorics.StableCutData
