import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs

private abbrev Coloring := Fin 16 → Fin 16 → Fin 16 → Bool
private abbrev Clause := List Nat

-- A literal encodes three four-bit coordinates followed by its sign bit.
private def encode (a b c : Fin 16) (p : Bool) : Nat :=
  a.val * 512 + b.val * 32 + c.val * 2 + p.toNat

private def opp (l : Nat) : Nat := if l % 2 = 0 then l+1 else l-1

private def value (h : Coloring) (l : Nat) : Bool :=
  if l % 2 = 0 then
    !h (Fin.ofNat 16 (l / 512)) (Fin.ofNat 16 (l / 32)) (Fin.ofNat 16 (l / 2))
  else
    h (Fin.ofNat 16 (l / 512)) (Fin.ofNat 16 (l / 32)) (Fin.ofNat 16 (l / 2))

private theorem value_encode (h : Coloring) (a b c : Fin 16) (p : Bool) :
    value h (encode a b c p) = (h a b c == p) := by
  let l := encode a b c p
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have ht : p.toNat < 2 := by cases p <;> decide
  have a' : Fin.ofNat 16 (l / 512) = a := by
    apply Fin.ext
    change l / 512 % 16 = a.val
    dsimp [l, encode]
    omega
  have b' : Fin.ofNat 16 (l / 32) = b := by
    apply Fin.ext
    change l / 32 % 16 = b.val
    dsimp [l, encode]
    omega
  have c' : Fin.ofNat 16 (l / 2) = c := by
    apply Fin.ext
    change l / 2 % 16 = c.val
    dsimp [l, encode]
    omega
  have hl : l % 2 = p.toNat := by dsimp [l, encode]; omega
  change value h l = _
  unfold value
  rw [a', b', c', hl]
  cases p <;> cases h a b c <;> rfl

private theorem value_flip (h : Coloring) (l : Nat) : value h (opp l) = !value h l := by
  have ha : opp l / 512 = l / 512 := by unfold opp; split_ifs <;> omega
  have hb : opp l / 32 = l / 32 := by unfold opp; split_ifs <;> omega
  have hc : opp l / 2 = l / 2 := by unfold opp; split_ifs <;> omega
  unfold value
  rw [ha,hb,hc]
  by_cases hp : l % 2 = 0
  · have hh : opp l % 2 ≠ 0 := by unfold opp; rw [if_pos hp]; omega
    simp [hp, hh]
  · have hh : opp l % 2 = 0 := by unfold opp; rw [if_neg hp]; omega
    simp [hp, hh]

private def FalseOn (h : Coloring) (c : Clause) : Prop :=
  ∀ l ∈ c, value h l = false

private abbrev Valid (h : Coloring) (c : Clause) : Prop := ¬ FalseOn h c

private inductive ValidList (h : Coloring) : List Clause → Prop where
  | nil : ValidList h []
  | cons : Valid h c → ValidList h Ek → ValidList h (c :: Ek)

private abbrev K {h : Coloring} {c : Clause} {Ek : List Clause} :=
  @ValidList.cons h c Ek

private def remaining (fs c : Clause) : Clause := c.filter (fun l => !fs.contains l)

private def rupCheck (fs : Clause) : List Clause → Bool
  | [] => false
  | c :: Ek =>
    match remaining fs c with
    | [] => true
    | [u] => rupCheck (opp u :: fs) Ek
    | _ => false

private theorem alreadyFalse {h : Coloring} {fs c : Clause} (ht : FalseOn h fs)
    (l : Nat) (hl : l ∈ c) (hn : l ∉ remaining fs c) : value h l = false := by
  apply ht
  by_contra hm
  apply hn
  simp [remaining, hl, hm]

private theorem rupSound {h : Coloring} {fs : Clause} {Ek : List Clause} (hc : ValidList h Ek)
    (ht : FalseOn h fs) (hok : rupCheck fs Ek = true) : False := by
  induction hc generalizing fs with
  | nil => simp [rupCheck] at hok
  | @cons c Ek hv hs ih =>
    rw [rupCheck] at hok
    cases he : remaining fs c with
    | nil =>
      apply hv
      intro l hl
      apply alreadyFalse ht l hl
      simp [he]
    | cons u us =>
      cases us with
      | nil =>
        have vu : value h u = true := by
          by_contra hnu
          have vf : value h u = false := Bool.eq_false_of_not_eq_true hnu
          apply hv
          intro l hl
          by_cases eq : l = u
          · simpa [eq] using vf
          · apply alreadyFalse ht l hl
            simp [he, eq]
        apply ih (fs := opp u :: fs) _ (by simpa [he] using hok)
        intro l hl
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp [value_flip, vu]
        · exact ht l hl
      | cons v vs => simp [he] at hok

private theorem R {h : Coloring} (c : Clause) {Ek : List Clause}
    (hs : ValidList h Ek) (hc : rupCheck c Ek = true) : Valid h c :=
  fun hp => rupSound hs hp hc

private theorem valid1 {h : Coloring} {a b c : Fin 16} {p : Bool}
    (hp : h a b c = p) : Valid h [encode a b c p] := by
  intro hn
  simpa [value_encode, hp] using hn (encode a b c p) (by simp)

private theorem valid2 {h : Coloring} {a b c d e f : Fin 16} {p q : Bool}
    (hp : h a b c = p ∨ h d e f = q) : Valid h [encode a b c p, encode d e f q] := by
  intro hn
  rcases hp with hp | hq
  · simpa [value_encode, hp] using hn (encode a b c p) (by simp)
  · simpa [value_encode, hq] using hn (encode d e f q) (by simp)

private theorem valid3 {h : Coloring} {a b c d e f g i j : Fin 16} {p q r : Bool}
    (hp : h a b c = p ∨ h d e f = q ∨ h g i j = r) :
    Valid h [encode a b c p, encode d e f q, encode g i j r] := by
  intro hn
  rcases hp with hp | hq | hr
  · simpa [value_encode, hp] using hn (encode a b c p) (by simp)
  · simpa [value_encode, hq] using hn (encode d e f q) (by simp)
  · simpa [value_encode, hr] using hn (encode g i j r) (by simp)

private theorem valid4 {h : Coloring} {a b c d e f g i j k l m : Fin 16} {p q r s : Bool}
    (hp : h a b c = p ∨ h d e f = q ∨ h g i j = r ∨ h k l m = s) :
    Valid h [encode a b c p, encode d e f q, encode g i j r, encode k l m s] := by
  intro hn
  rcases hp with hp | hq | hr | hs
  · simpa [value_encode, hp] using hn (encode a b c p) (by simp)
  · simpa [value_encode, hq] using hn (encode d e f q) (by simp)
  · simpa [value_encode, hr] using hn (encode g i j r) (by simp)
  · simpa [value_encode, hs] using hn (encode k l m s) (by simp)

private theorem packetFacts (h : Coloring) (a b c d : Fin 16)
    (H : (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) :
    Valid h [encode a b c true, encode a c d true, encode a b d false] ∧
    Valid h [encode a b d true, encode a b c false, encode a c d false] ∧
    Valid h [encode a b c true, encode b c d true, encode a b d false] ∧
    Valid h [encode a b d true, encode a b c false, encode b c d false] ∧
    Valid h [encode a b c true, encode b c d true, encode a c d false] ∧
    Valid h [encode a c d true, encode a b c false, encode b c d false] ∧
    Valid h [encode a b d true, encode b c d true, encode a c d false] ∧
    Valid h [encode a c d true, encode a b d false, encode b c d false] := by
  have gates : (h a b c = true ∨ h a c d = true ∨ h a b d = false) ∧
    (h a b d = true ∨ h a b c = false ∨ h a c d = false) ∧
    (h a b c = true ∨ h b c d = true ∨ h a b d = false) ∧
    (h a b d = true ∨ h a b c = false ∨ h b c d = false) ∧
    (h a b c = true ∨ h b c d = true ∨ h a c d = false) ∧
    (h a c d = true ∨ h a b c = false ∨ h b c d = false) ∧
    (h a b d = true ∨ h b c d = true ∨ h a c d = false) ∧
    (h a c d = true ∨ h a b d = false ∨ h b c d = false) := by
    cases e1 : h a b c <;> cases e2 : h a b d <;> cases e3 : h a c d <;> cases e4 : h b c d <;> simp_all
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := gates
  exact ⟨valid3 a1,valid3 a2,valid3 a3,valid3 a4,valid3 a5,valid3 a6,valid3 a7,valid3 a8⟩


private class Frame (h : outParam Coloring) where
  hp : ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  no : ¬ (
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false))
  s0 : h 6 7 8 = true
  s1 : h 7 8 9 = true
  s2 : ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false)
  s3 : ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false)
  s4 : h 4 5 6 = false ∧ h 9 10 11 = false
  s5 : h 1 2 3 = true ∧ h 11 13 14 = true
  s6 : h 1 2 4 = true ∧ h 11 12 13 = true

section
variable {h : Coloring} [f : Frame h]
include f
namespace CupCertificate

private theorem g1 (a b c d e : Fin 16) (w : a < b ∧ b < c ∧ c < d ∧ d < e) :
    Valid h [encode a b c false, encode b c d false, encode c d e false] := by
  obtain ⟨ab, bc, Hd, de⟩ := w
  apply valid3
  by_contra! ng
  exact Frame.no (Or.inl ⟨a,b,c,d,e,ab,bc,Hd,de,by simpa using ng⟩)
private theorem g2 (a b c d e f : Fin 16) (w : a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f) :
    Valid h [encode a b c true, encode b c d true, encode c d e true, encode d e f true] := by
  obtain ⟨ab, bc, Hd, de, ef⟩ := w
  apply valid4
  by_contra! ng
  exact Frame.no (Or.inr (Or.inl ⟨a,b,c,d,e,f,ab,bc,Hd,de,ef,by simpa using ng⟩))
private theorem g3 (a b x y u v : Fin 16)
    (w : a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b) :
    Valid h [encode a u v true, encode u v b true, encode a x y false, encode x y b false] := by
  obtain ⟨ax, xy, yb, au, uv, vb⟩ := w
  apply valid4
  by_contra! ng
  have e : h a u v = false ∧ h u v b = false ∧ h a x y = true ∧ h x y b = true := by
    simpa using ng
  exact Frame.no (Or.inr (Or.inr (Or.inl ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,e.2.2.1,e.2.2.2,e.1,e.2.1⟩)))
private theorem g4 (a b x u v w : Fin 16)
    (t : a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b) :
    Valid h [encode a u v true, encode u v w true, encode v w b true, encode a x b false] := by
  obtain ⟨ax, xb, au, uv, vw, wb⟩ := t
  apply valid4
  by_contra! ng
  have e : h a u v = false ∧ h u v w = false ∧ h v w b = false ∧ h a x b = true := by
    simpa using ng
  exact Frame.no (Or.inr (Or.inr (Or.inr ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,e.2.2.2,e.1,e.2.1,e.2.2.1⟩)))
private abbrev pk (a b c d : Fin 16) (t : a < b ∧ b < c ∧ c < d) :=
  packetFacts h a b c d (Frame.hp a b c d t.1 t.2.1 t.2.2)
private theorem BaseSpecial0_pos0 : Valid h [encode 6 7 8 true] := by
  apply valid1
  have hs := Frame.s0 (h := h)
  cases e0 : h 6 7 8 <;> simp_all
private theorem BaseSpecial1_pos0 : Valid h [encode 7 8 9 true] := by
  apply valid1
  have hs := Frame.s1 (h := h)
  cases e0 : h 7 8 9 <;> simp_all
private theorem BaseSpecial2_neg0 : Valid h [encode 0 1 2 true, encode 1 2 3 true, encode 2 3 4 true] := by
  apply valid3
  have hs := Frame.s2 (h := h)
  cases e0 : h 0 1 2 <;> cases e1 : h 1 2 3 <;> cases e2 : h 2 3 4 <;> simp_all
private theorem BaseSpecial3_neg0 : Valid h [encode 11 12 13 true, encode 12 13 14 true, encode 13 14 15 true] := by
  apply valid3
  have hs := Frame.s3 (h := h)
  cases e0 : h 11 12 13 <;> cases e1 : h 12 13 14 <;> cases e2 : h 13 14 15 <;> simp_all
private theorem BaseSpecial4_pos0 : Valid h [encode 4 5 6 false] := by
  apply valid1
  have hs := Frame.s4 (h := h)
  cases e0 : h 4 5 6 <;> cases e1 : h 9 10 11 <;> simp_all
private theorem BaseSpecial4_pos1 : Valid h [encode 9 10 11 false] := by
  apply valid1
  have hs := Frame.s4 (h := h)
  cases e0 : h 4 5 6 <;> cases e1 : h 9 10 11 <;> simp_all
private theorem BaseSpecial5_pos0 : Valid h [encode 1 2 3 true] := by
  apply valid1
  have hs := Frame.s5 (h := h)
  cases e0 : h 1 2 3 <;> cases e1 : h 11 13 14 <;> simp_all
private theorem BaseSpecial5_pos1 : Valid h [encode 11 13 14 true] := by
  apply valid1
  have hs := Frame.s5 (h := h)
  cases e0 : h 1 2 3 <;> cases e1 : h 11 13 14 <;> simp_all
private theorem BaseSpecial6_pos0 : Valid h [encode 1 2 4 true] := by
  apply valid1
  have hs := Frame.s6 (h := h)
  cases e0 : h 1 2 4 <;> cases e1 : h 11 12 13 <;> simp_all
private theorem BaseSpecial6_pos1 : Valid h [encode 11 12 13 true] := by
  apply valid1
  have hs := Frame.s6 (h := h)
  cases e0 : h 1 2 4 <;> cases e1 : h 11 12 13 <;> simp_all

abbrev qqc := BaseSpecial1_pos0
abbrev qqb := BaseSpecial0_pos0
abbrev qax := g1 6 7 8 9 10 (by decide)
abbrev qqj := R [4404] (K qqc (K qqb (K qax .nil))) (by decide +kernel)
abbrev qay := g1 6 7 8 9 11 (by decide)
abbrev qqk := R [4406] (K qqc (K qqb (K qay .nil))) (by decide +kernel)
abbrev qaz := g1 6 7 8 9 12 (by decide)
abbrev qql := R [4408] (K qqc (K qqb (K qaz .nil))) (by decide +kernel)
abbrev qaA := g1 6 7 8 9 13 (by decide)
abbrev qqm := R [4410] (K qqc (K qqb (K qaA .nil))) (by decide +kernel)
abbrev qaB := g1 6 7 8 9 14 (by decide)
abbrev qqn := R [4412] (K qqc (K qqb (K qaB .nil))) (by decide +kernel)
abbrev q4l := (pk 6 7 8 9 (by decide)).2.2.2.1
abbrev qqo := R [3315] (K qqc (K qqb (K q4l .nil))) (by decide +kernel)
abbrev q4m := (pk 6 7 8 9 (by decide)).2.2.2.2.2.1
abbrev qqp := R [3347] (K qqc (K qqb (K q4m .nil))) (by decide +kernel)
abbrev q6I := g1 0 6 7 8 9 (by decide)
abbrev qqq := R [206] (K qqc (K qqb (K q6I .nil))) (by decide +kernel)
abbrev q8m := g1 1 6 7 8 9 (by decide)
abbrev qqr := R [718] (K qqc (K qqb (K q8m .nil))) (by decide +kernel)
abbrev q8y := g1 2 6 7 8 9 (by decide)
abbrev qqs := R [1230] (K qqc (K qqb (K q8y .nil))) (by decide +kernel)
abbrev q9e := g1 3 6 7 8 9 (by decide)
abbrev qqt := R [1742] (K qqc (K qqb (K q9e .nil))) (by decide +kernel)
abbrev q9F := g1 4 6 7 8 9 (by decide)
abbrev qqu := R [2254] (K qqc (K qqb (K q9F .nil))) (by decide +kernel)
abbrev q9W := g1 5 6 7 8 9 (by decide)
abbrev qqv := R [2766] (K qqc (K qqb (K q9W .nil))) (by decide +kernel)
abbrev qqd := BaseSpecial4_pos0
abbrev q2U := (pk 4 5 6 7 (by decide)).1
abbrev qqw := R [2222] (K qqd (K qqu (K q2U .nil))) (by decide +kernel)
abbrev qqe := BaseSpecial4_pos1
abbrev q57 := (pk 8 9 10 11 (by decide)).2.2.2.2.1
abbrev qqx := R [4438] (K qqe (K qqj (K q57 .nil))) (by decide +kernel)
abbrev qqi := BaseSpecial6_pos1
abbrev qqg := BaseSpecial5_pos1
abbrev q5C := (pk 11 12 13 14 (by decide)).2.1
abbrev qqy := R [6045] (K qqi (K qqg (K q5C .nil))) (by decide +kernel)
abbrev qqh := BaseSpecial6_pos0
abbrev qbk := g1 11 12 13 14 15 (by decide)
abbrev qbj := g1 10 11 13 14 15 (by decide)
abbrev qpT := g4 8 13 12 9 10 11 (by decide)
abbrev qfa := g2 4 8 9 10 11 13 (by decide)
abbrev q7e := g1 1 2 4 8 9 (by decide)
abbrev qed := g2 2 4 8 12 13 14 (by decide)
abbrev q3w := (pk 4 7 8 12 (by decide)).2.2.2.2.2.2.1
abbrev qem := g2 2 7 8 12 13 14 (by decide)
abbrev q5w := (pk 10 11 12 13 (by decide)).2.2.2.1
abbrev qnF := g4 4 12 7 5 10 11 (by decide)
abbrev q75 := g1 1 2 4 5 10 (by decide)
abbrev qdI := g2 2 4 5 6 7 14 (by decide)
abbrev qii := g4 2 8 7 4 5 6 (by decide)
abbrev qpr := g4 6 14 7 8 12 13 (by decide)
abbrev qoQ := g3 5 12 6 8 10 11 (by decide)
abbrev qqz := R [2903,3865,7134] (K qqg (K qqj (K qqe (K qqi (K qqh (K qqv (K qqd (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K q3w (K qem (K q5w (K qnF (K q75 (K qdI (K qii (K qpr (K qoQ .nil)))))))))))))))))))))) (by decide +kernel)
abbrev qqf := BaseSpecial5_pos0
abbrev qbh := g1 9 11 13 14 15 (by decide)
abbrev q5t := (pk 9 11 12 13 (by decide)).2.2.2.1
abbrev q5m := (pk 9 10 11 12 (by decide)).1
abbrev qfg := g2 8 9 10 12 13 14 (by decide)
abbrev qb6 := g1 6 10 12 13 15 (by decide)
abbrev qnL := g4 4 12 8 5 6 10 (by decide)
abbrev qas := g1 5 10 12 13 15 (by decide)
abbrev qnK := g4 4 12 8 5 6 7 (by decide)
abbrev qpb := g4 6 12 7 9 10 11 (by decide)
abbrev qeI := g2 3 8 9 10 11 13 (by decide)
abbrev q70 := g1 1 2 3 8 9 (by decide)
abbrev qdB := g2 2 3 8 12 13 14 (by decide)
abbrev qa7 := g1 5 6 10 11 15 (by decide)
abbrev qpa := g3 6 12 7 8 10 11 (by decide)
abbrev qnS := g4 4 12 8 6 10 11 (by decide)
abbrev q2O := (pk 3 7 8 12 (by decide)).2.2.2.2.2.2.1
abbrev q78 := g1 1 2 4 6 10 (by decide)
abbrev qip := g3 2 9 7 8 4 6 (by decide)
abbrev q8E := g1 3 4 6 9 10 (by decide)
abbrev q9y := g1 4 5 10 11 15 (by decide)
abbrev qmg := g4 3 12 7 4 5 10 (by decide)
abbrev q6J := g1 1 2 3 4 5 (by decide)
abbrev qd5 := g2 2 3 4 6 7 14 (by decide)
abbrev qig := g4 2 8 7 3 4 6 (by decide)
abbrev qnt := g3 4 12 6 8 5 10 (by decide)
abbrev qqA := R [5502,6590,7134] (K qqv (K qqd (K qqg (K qqj (K qqe (K qqi (K qqb (K qqh (K qqc (K qqf (K qqu (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K qbh (K q5t (K q5m (K qfg (K qb6 (K qnL (K qas (K q5w (K qnK (K qpb (K qeI (K q70 (K qdB (K qa7 (K qpa (K qnS (K qem (K q2O (K q78 (K qip (K q8E (K qqz (K q9y (K qmg (K q6J (K qd5 (K qig (K qpr (K qnt .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q6C := g1 0 4 5 10 11 (by decide)
abbrev q8B := g1 3 4 5 10 11 (by decide)
abbrev qfn := g3 0 6 2 3 4 5 (by decide)
abbrev qd2 := g2 2 3 4 5 6 7 (by decide)
abbrev qin := g3 2 9 7 8 3 6 (by decide)
abbrev q6b := g1 0 2 3 4 11 (by decide)
abbrev qm5 := g3 3 12 6 9 4 11 (by decide)
abbrev qqB := R [2228,3384,70,2902,1264,2425] (K qqv (K qqd (K qqc (K q6C (K q8B (K qfn (K qd2 (K qin (K q6b (K qm5 .nil)))))))))) (by decide +kernel)
abbrev qq2 := g4 8 15 14 9 10 11 (by decide)
abbrev qq6 := g3 9 15 12 13 10 11 (by decide)
abbrev qnV := g4 4 12 8 9 10 11 (by decide)
abbrev q7g := g1 1 2 4 9 10 (by decide)
abbrev qmo := g4 3 12 8 9 10 11 (by decide)
abbrev q72 := g1 1 2 3 9 10 (by decide)
abbrev q9V := g1 4 11 13 14 15 (by decide)
abbrev q3L := (pk 4 11 12 13 (by decide)).2.2.2.1
abbrev qcA := g2 0 7 8 12 13 14 (by decide)
abbrev qf5 := g2 4 7 8 12 13 14 (by decide)
abbrev qpJ := g4 7 14 8 8 12 13 (by decide)
abbrev qg4 := g3 0 9 7 8 2 3 (by decide)
abbrev qg5 := g3 0 9 7 8 2 4 (by decide)
abbrev q8J := g1 3 4 7 8 9 (by decide)
abbrev qn1 := g3 4 9 7 8 5 6 (by decide)
abbrev q50 := (pk 7 8 14 15 (by decide)).2.2.2.2.1
abbrev qeO := g2 4 5 6 7 14 15 (by decide)
abbrev qps := g4 6 14 7 9 12 13 (by decide)
abbrev q3U := (pk 5 6 9 12 (by decide)).2.2.2.1
abbrev qae := g1 5 6 12 13 15 (by decide)
abbrev qnv := g3 4 12 6 9 5 10 (by decide)
abbrev qde := g2 2 3 4 7 14 15 (by decide)
abbrev q6g := g1 0 2 4 6 12 (by decide)
abbrev qoH := g4 4 14 7 6 12 13 (by decide)
abbrev qqC := R [3865,6590,7134] (K qqh (K qqg (K qqi (K qqj (K qqe (K qqd (K qqv (K qqf (K qqc (K qqA (K qq2 (K qq6 (K qbk (K qbh (K q5t (K q5m (K qfg (K qas (K qbj (K q5w (K qpT (K qfa (K q7e (K qed (K qnV (K q7g (K qeI (K q70 (K qdB (K qmo (K q72 (K q9V (K q3L (K qcA (K qem (K qf5 (K qpJ (K q2O (K qqz (K qg4 (K qg5 (K q8J (K qn1 (K q50 (K qeO (K qps (K q3U (K qae (K qqB (K qmg (K qnv (K q6J (K qip (K qde (K q6g (K qoH .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qaS := g1 6 7 12 13 15 (by decide)
abbrev q8c := g1 1 5 6 10 11 (by decide)
abbrev qgZ := g3 1 7 2 4 5 6 (by decide)
abbrev qe8 := g2 2 4 7 12 13 14 (by decide)
abbrev qgW := g3 1 7 2 3 5 6 (by decide)
abbrev qdx := g2 2 3 7 12 13 14 (by decide)
abbrev q90 := g1 3 5 6 10 11 (by decide)
abbrev qes := g2 2 8 9 10 11 13 (by decide)
abbrev qnx := g3 4 12 7 8 5 10 (by decide)
abbrev qe2 := g2 2 4 7 8 14 15 (by decide)
abbrev qpn := g3 6 14 7 8 12 13 (by decide)
abbrev qpK := g4 7 14 8 9 12 13 (by decide)
abbrev qnA := g3 4 12 7 9 5 10 (by decide)
abbrev qlR := g3 3 12 4 7 5 6 (by decide)
abbrev qis := g4 2 9 8 3 4 7 (by decide)
abbrev qqD := R [2229,6590,7134] (K qqh (K qqg (K qqj (K qqe (K qqv (K qqd (K qqi (K qqf (K qqb (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K qnK (K qaS (K qbh (K q5t (K q5m (K qfg (K qb6 (K qnL (K q5w (K qqC (K qpa (K q8c (K qgZ (K qe8 (K qgW (K qdx (K q90 (K qqA (K qq2 (K qq6 (K qas (K qes (K qmg (K qnx (K q6J (K qe2 (K qpn (K qpK (K qae (K qnA (K qlR (K qis .nil))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qba := g1 6 11 13 14 15 (by decide)
abbrev q4K := (pk 6 11 12 13 (by decide)).2.2.2.1
abbrev qnM := g4 4 12 8 5 6 11 (by decide)
abbrev q9S := g1 4 10 12 13 15 (by decide)
abbrev q3W := (pk 5 6 10 11 (by decide)).2.2.2.2.2.2.2
abbrev q3g := (pk 4 5 10 11 (by decide)).2.2.2.2.2.1
abbrev q7Z := g1 1 4 5 10 11 (by decide)
abbrev q7h := g1 1 2 4 10 11 (by decide)
abbrev qh3 := g4 1 7 2 4 5 6 (by decide)
abbrev qmf := g4 3 12 7 4 5 6 (by decide)
abbrev qiV := g3 2 12 7 8 4 10 (by decide)
abbrev q5F := g1 0 1 2 3 4 (by decide)
abbrev qbr := g2 0 1 2 7 8 14 (by decide)
abbrev qqE := R [6590,7134] (K qqj (K qqe (K qqg (K qqi (K qqh (K qqv (K qqd (K qqf (K qqb (K qba (K q4K (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K qnM (K qnK (K qbh (K q5t (K q5m (K qfg (K q5w (K qaS (K q9S (K qb6 (K qnL (K qqC (K qpa (K q3W (K q8c (K qgW (K qdx (K qqD (K q3g (K q7Z (K q8B (K q7h (K qh3 (K qd2 (K qmf (K qiV (K q5F (K qae (K qbr (K qpn .nil))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qcF := g2 0 8 9 10 11 13 (by decide)
abbrev q8t := g1 2 4 5 10 11 (by decide)
abbrev q9z := g1 4 5 10 12 13 (by decide)
abbrev qfN := g4 0 7 3 4 5 6 (by decide)
abbrev qgg := g4 0 9 8 4 5 6 (by decide)
abbrev qgU := g3 1 7 2 3 4 5 (by decide)
abbrev q1s := (pk 2 4 5 6 (by decide)).2.2.2.2.1
abbrev qq8 := g3 9 15 12 14 10 11 (by decide)
abbrev q6O := g1 1 2 3 4 11 (by decide)
abbrev qm8 := g3 3 12 7 8 4 11 (by decide)
abbrev qbl := g2 0 1 2 5 6 7 (by decide)
abbrev qg7 := g4 0 9 8 1 2 7 (by decide)
abbrev q1i := (pk 2 3 7 8 (by decide)).2.2.2.2.1
abbrev qcw := g2 0 3 7 8 14 15 (by decide)
abbrev q7r := g1 1 2 5 10 11 (by decide)
abbrev qbs := g2 0 1 2 7 8 15 (by decide)
abbrev qpj := g3 6 14 7 8 9 12 (by decide)
abbrev qiZ := g3 2 12 7 9 5 10 (by decide)
abbrev qa2 := g1 5 6 9 12 13 (by decide)
abbrev qpM := g4 7 15 8 9 12 13 (by decide)
abbrev qqF := R [2228,3864,6622,7134] (K qqh (K qqg (K qqi (K qqw (K qqd (K qqe (K qqj (K qqf (K qqv (K qqb (K qba (K q4K (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K qnM (K q5w (K qpa (K q3W (K qqE (K qbh (K q5t (K q5m (K qfg (K qcF (K q9V (K q3L (K q6C (K q7Z (K q8t (K q8B (K q9y (K q9z (K qfN (K qgg (K qgU (K qh3 (K q1s (K qd2 (K qq8 (K qq2 (K q6O (K q5F (K qm8 (K qbl (K qg7 (K q1i (K qcw (K q7r (K qbs (K qpj (K qiZ (K qa2 (K qpM .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qec := g2 2 4 8 10 11 13 (by decide)
abbrev qn6 := g4 4 10 8 5 6 7 (by decide)
abbrev qaN := g1 6 7 10 12 13 (by decide)
abbrev q4L := (pk 7 8 10 12 (by decide)).1
abbrev qdA := g2 2 3 8 10 11 13 (by decide)
abbrev qlc := g4 3 9 8 4 5 6 (by decide)
abbrev qlg := g3 3 10 7 8 4 5 (by decide)
abbrev qlj := g4 3 10 8 4 5 6 (by decide)
abbrev qmk := g4 3 12 8 4 5 10 (by decide)
abbrev q8a := g1 1 5 6 9 10 (by decide)
abbrev qa8 := g1 5 6 10 12 13 (by decide)
abbrev qat := g1 5 10 12 14 15 (by decide)
abbrev qpl := g3 6 14 7 8 10 12 (by decide)
abbrev qdv := g2 2 3 7 8 14 15 (by decide)
abbrev qqG := R [1675,3864,6622,7134] (K qqh (K qqx (K qqg (K qqi (K qqd (K qqf (K qqv (K qqe (K qqj (K qqb (K qqF (K qbj (K q5w (K qpa (K qbk (K qbh (K q5t (K q5m (K qfg (K qfa (K q7e (K qec (K qn6 (K qaN (K q4L (K qpT (K qed (K qnK (K qpb (K qeI (K q70 (K qdB (K qdA (K qlc (K qlg (K qlj (K qmk (K q8a (K qa8 (K qa7 (K qat (K qgW (K qq2 (K qpl (K qdv .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qaw := g1 5 11 13 14 15 (by decide)
abbrev q4j := (pk 5 11 12 13 (by decide)).2.2.2.1
abbrev qm9 := g3 3 12 7 8 5 11 (by decide)
abbrev qnO := g4 4 12 8 5 7 10 (by decide)
abbrev qpF := g4 7 12 8 9 10 11 (by decide)
abbrev q47 := (pk 5 7 9 10 (by decide)).2.2.2.2.2.2.2
abbrev q3Q := (pk 5 6 9 10 (by decide)).2.1
abbrev q8Z := g1 3 5 6 9 10 (by decide)
abbrev qh2 := g4 1 7 2 3 5 6 (by decide)
abbrev qma := g3 3 12 7 8 6 10 (by decide)
abbrev q5V := g1 0 1 3 5 11 (by decide)
abbrev q7R := g1 1 3 6 10 11 (by decide)
abbrev qfH := g4 0 7 2 1 3 6 (by decide)
abbrev qqH := R [2770,78,590,1776,3864,7134] (K qqb (K qqx (K qqd (K qqw (K qqh (K qqj (K qqe (K qqg (K qqi (K qqv (K qqt (K qaw (K q4j (K qm9 (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K qbh (K q5t (K q5m (K qfg (K qec (K qn6 (K qaN (K qnO (K q5w (K qpF (K q47 (K qpa (K qnK (K qpb (K q3Q (K q8Z (K qa8 (K qh2 (K qma (K q5V (K q7R (K qfH .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q2I := (pk 3 5 9 10 (by decide)).2.1
abbrev q2E := (pk 3 5 7 10 (by decide)).2.2.2.1
abbrev q6S := g1 1 2 3 5 11 (by decide)
abbrev qim := g3 2 9 7 8 3 5 (by decide)
abbrev qcM := g2 1 2 7 8 14 15 (by decide)
abbrev qcm := g2 0 2 7 8 14 15 (by decide)
abbrev qit := g4 2 9 8 3 5 6 (by decide)
abbrev q7K := g1 1 3 5 6 11 (by decide)
abbrev qgX := g3 1 7 2 4 3 5 (by decide)
abbrev qqI := R [4575,1717,1135,3869,3864,7134] (K qqx (K qqv (K qqw (K qqj (K qqe (K qqg (K qqi (K qqf (K qqc (K qqd (K qqh (K qbj (K q5w (K qbk (K qpT (K qeI (K q70 (K qdB (K qmo (K q2I (K qfa (K q7e (K qed (K qbh (K q5t (K q5m (K qfg (K qec (K qn6 (K qaN (K qnO (K q2E (K qba (K q4K (K qnM (K qes (K qaw (K q4j (K qdv (K qm9 (K q6S (K qim (K qcM (K qcm (K qqH (K qn1 (K qit (K qe2 (K q7K (K qgX .nil)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q9a := g1 3 5 10 12 13 (by decide)
abbrev q5r := (pk 9 10 12 14 (by decide)).2.2.2.2.1
abbrev qq3 := g4 8 15 14 9 12 13 (by decide)
abbrev qaM := g1 6 7 10 11 15 (by decide)
abbrev qaJ := g1 6 7 9 12 13 (by decide)
abbrev qnU := g4 4 12 8 7 10 11 (by decide)
abbrev qn5 := g3 4 10 7 9 5 6 (by decide)
abbrev q7c := g1 1 2 4 7 10 (by decide)
abbrev qe5 := g2 2 4 7 9 12 14 (by decide)
abbrev qqJ := R [2904,1135,3869,3864,6622,7134] (K qqx (K qqv (K qqb (K qqg (K qqi (K qqe (K qqj (K qql (K qqo (K qqd (K qqh (K qbj (K q5w (K qpF (K qpa (K qqE (K qfa (K q7e (K qec (K qn6 (K qbk (K qpT (K qed (K qbh (K q5t (K q5m (K qfg (K q9a (K qat (K q5r (K qqI (K qq2 (K qq3 (K qaM (K qa7 (K qaJ (K qnU (K qn5 (K q7c (K qe5 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q4H := (pk 6 10 11 15 (by decide)).2.2.2.2.2.1
abbrev qld := g3 3 10 4 7 5 6 (by decide)
abbrev q93 := g1 3 5 6 11 15 (by decide)
abbrev qqK := R [5502,1678,3414,7134] (K qqx (K qqv (K qqh (K qqj (K qqe (K qqd (K qqg (K qqi (K qba (K q4K (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K qnM (K qec (K qn6 (K q5w (K qaM (K qa7 (K q4H (K qnU (K qld (K q93 .nil)))))))))))))))))))))))))) (by decide +kernel)
abbrev qd9 := g2 2 3 4 7 8 14 (by decide)
abbrev qeX := g2 4 5 7 8 14 15 (by decide)
abbrev q95 := g1 3 5 7 8 9 (by decide)
abbrev q7N := g1 1 3 5 10 11 (by decide)
abbrev qqL := R [1135,3869,3864,6622,7134] (K qqb (K qqd (K qqg (K qqi (K qqf (K qqe (K qqj (K qqw (K qqc (K qqh (K qqG (K q6J (K qqF (K qba (K q4K (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K qnM (K q5w (K qpa (K q3W (K qqJ (K qnx (K qd9 (K qqK (K qq2 (K qeX (K qqI (K qe2 (K q95 (K q7N (K qgX .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q6X := g1 1 2 3 7 10 (by decide)
abbrev q6Z := g1 1 2 3 7 14 (by decide)
abbrev q18 := (pk 2 3 4 7 (by decide)).2.2.1
abbrev qlZ := g3 3 12 4 8 7 10 (by decide)
abbrev qmn := g4 3 12 8 7 10 11 (by decide)
abbrev q2u := (pk 3 4 7 14 (by decide)).2.2.2.2.2.1
abbrev q67 := g1 0 1 5 6 11 (by decide)
abbrev q8f := g1 1 5 7 10 11 (by decide)
abbrev q3y := (pk 4 7 8 14 (by decide)).2.2.2.2.2.2.1
abbrev qfw := g3 0 7 2 3 1 5 (by decide)
abbrev qbT := g2 0 2 3 4 8 14 (by decide)
abbrev qqM := R [3869,3864,6622,7134] (K qqx (K qqd (K qqw (K qqh (K qqg (K qqj (K qqe (K qqi (K qqf (K qqv (K qqG (K q6J (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K qbh (K q5t (K q5m (K qfg (K qec (K qn6 (K qaN (K qnO (K qba (K q4K (K qnM (K qeI (K q70 (K qdB (K q5w (K qqL (K q6X (K q6Z (K qgW (K q18 (K qlZ (K qmn (K q2u (K q67 (K q8f (K q3y (K qfw (K qbT .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q6Y := g1 1 2 3 7 11 (by decide)
abbrev q2F := (pk 3 5 7 10 (by decide)).2.2.2.2.2.1
abbrev q2G := (pk 3 5 7 11 (by decide)).1
abbrev q2A := (pk 3 5 6 11 (by decide)).2.2.2.1
abbrev qlf := g3 3 10 4 9 5 6 (by decide)
abbrev qgc := g4 0 9 8 2 3 4 (by decide)
abbrev qqN := R [1134,1129,3414,7134] (K qqx (K qqd (K qqw (K qqh (K qqg (K qqj (K qqe (K qqi (K qqf (K qqv (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K qbh (K q5t (K q5m (K qfg (K qec (K qn6 (K qaN (K qnO (K q5w (K qnV (K qba (K q4K (K qnM (K qeI (K q70 (K qdB (K qcF (K q6X (K q6Y (K qgW (K q2F (K qmn (K q2G (K q67 (K q8c (K q8f (K q2A (K qfw (K qlf (K qgc .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qaF := g1 6 7 8 14 15 (by decide)
abbrev qb7 := g1 6 10 12 14 15 (by decide)
abbrev qoI := g4 4 14 8 7 10 12 (by decide)
abbrev qe7 := g2 2 4 7 10 12 14 (by decide)
abbrev qcf := g2 0 2 4 8 14 15 (by decide)
abbrev qfz := g3 0 7 2 4 1 5 (by decide)
abbrev qqO := R [684,2293,687,3864,6622,7134] (K qqh (K qqx (K qqv (K qqe (K qqj (K qqg (K qqi (K qqb (K qqd (K qqM (K qaF (K qbj (K q5w (K qpa (K qbk (K qbh (K q5t (K q5m (K qfg (K qfa (K q7e (K qec (K qn6 (K qaN (K qba (K q4K (K qpT (K qed (K qnM (K q67 (K q8c (K qnL (K qb7 (K qoI (K qe7 (K qcf (K qfz .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q1B := (pk 2 4 7 8 (by decide)).2.2.2.2.2.2.1
abbrev q8K := g1 3 4 7 9 10 (by decide)
abbrev q8M := g1 3 4 7 10 11 (by decide)
abbrev qh0 := g3 1 7 3 4 5 6 (by decide)
abbrev qjL := g4 2 12 8 4 7 10 (by decide)
abbrev qcq := g2 0 2 8 12 13 14 (by decide)
abbrev qcP := g2 1 2 8 12 13 14 (by decide)
abbrev qei := g2 2 4 9 12 13 14 (by decide)
abbrev q0k := (pk 0 2 7 8 (by decide)).2.2.1
abbrev qhb := g3 1 9 2 8 3 4 (by decide)
abbrev qm0 := g3 3 12 4 9 5 10 (by decide)
abbrev qfL := g4 0 7 2 3 5 6 (by decide)
abbrev q6w := g1 0 3 5 10 11 (by decide)
abbrev qqP := R [3926,1678,3864,6622,7134] (K qqx (K qqw (K qqc (K qqj (K qqb (K qqg (K qqi (K qqe (K qqh (K qqo (K qqd (K qqv (K qbj (K q5w (K qpa (K qqK (K qq8 (K qfa (K q7e (K q8J (K q1B (K qpF (K q8K (K qba (K q4K (K qbk (K qpT (K qed (K qnM (K q3W (K qbh (K q5t (K q5m (K qfg (K qec (K qn6 (K qaN (K qnO (K qnV (K q7g (K qes (K q8f (K q8M (K qqO (K qgZ (K qh0 (K qe7 (K qe5 (K qjL (K qat (K qb7 (K qaJ (K qcq (K qcP (K qnL (K qei (K q0k (K qhb (K q90 (K qm0 (K qfL (K q6w .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qfq := g3 0 6 2 4 3 5 (by decide)
abbrev qjJ := g4 2 12 8 4 6 10 (by decide)
abbrev qqQ := R [107,1709,3417,72,2261,1265,7134] (K qqi (K qqg (K qqj (K qqe (K qqv (K qbj (K qpT (K qbk (K qfq (K qfL (K qjJ (K q0k (K qcq .nil))))))))))))) (by decide +kernel)
abbrev qgf := g4 0 9 8 2 4 7 (by decide)
abbrev q7F := g1 1 3 4 7 10 (by decide)
abbrev q6q := g1 0 3 4 7 10 (by decide)
abbrev q2k := (pk 3 4 6 7 (by decide)).1
abbrev q8G := g1 3 4 6 10 11 (by decide)
abbrev qaT := g1 6 7 12 14 15 (by decide)
abbrev qlS := g3 3 12 4 7 5 10 (by decide)
abbrev qkZ := g4 2 14 8 4 7 12 (by decide)
abbrev qfZ := g3 0 9 2 8 3 4 (by decide)
abbrev qbA := g2 0 1 2 8 14 15 (by decide)
abbrev qjx := g4 2 12 8 3 5 10 (by decide)
abbrev q5G := g1 0 1 2 3 5 (by decide)
abbrev qqR := R [2772,1678,3864,6622,7134] (K qqv (K qqd (K qqc (K qqt (K qqo (K qqj (K qqe (K qqg (K qqh (K qqi (K qqb (K qqf (K qbk (K qbj (K q5w (K qpT (K qfa (K q7e (K qed (K qnV (K q7g (K qpa (K qqK (K qq8 (K qpF (K q8K (K qqP (K qnU (K q7c (K qe5 (K qaJ (K qei (K qcF (K qgf (K q7F (K q6q (K q2k (K q8G (K q8J (K q1B (K qqM (K qaF (K qba (K q4K (K qnM (K q3W (K qnK (K qaT (K qbh (K q5t (K q5m (K qfg (K qes (K qa8 (K q90 (K qpl (K qat (K qqQ (K q6w (K qlS (K qm0 (K qkZ (K qfZ (K qhb (K qcq (K qbA (K qjx (K q5G .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qiu := g4 2 9 8 4 5 6 (by decide)
abbrev q5K := g1 0 1 2 4 5 (by decide)
abbrev qhm := g3 1 10 2 4 5 6 (by decide)
abbrev qhg := g3 1 9 2 8 5 6 (by decide)
abbrev ql3 := g4 2 14 8 4 10 12 (by decide)
abbrev qqS := R [685,5533,2771,2773,2393,4575,1298] (K qqd (K qqh (K qiu (K q5K (K qhm (K qhg (K ql3 (K qbA .nil)))))))) (by decide +kernel)
abbrev qd0 := g2 1 8 9 10 11 13 (by decide)
abbrev q2r := (pk 3 4 7 10 (by decide)).2.1
abbrev q8U := g1 3 4 10 12 13 (by decide)
abbrev qhl := g4 1 9 8 4 5 6 (by decide)
abbrev q9j := g1 3 6 10 12 13 (by decide)
abbrev q2B := (pk 3 5 6 11 (by decide)).2.2.2.2.2.1
abbrev qfk := g3 0 5 2 4 1 3 (by decide)
abbrev q5Y := g1 0 1 3 6 11 (by decide)
abbrev qhq := g3 1 10 4 7 3 6 (by decide)
abbrev q0a := (pk 0 1 4 5 (by decide)).2.2.2.1
abbrev qgb := g4 0 9 8 1 4 7 (by decide)
abbrev qqT := R [1678,3864,6622,7134] (K qqf (K qqx (K qqv (K qqw (K qqg (K qqj (K qqe (K qqi (K qqb (K qqh (K qqd (K qqM (K qaF (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K qbh (K q5t (K q5m (K qfg (K qec (K qn6 (K qaN (K qnO (K q5w (K qpF (K q47 (K qba (K q4K (K qnM (K qeI (K q70 (K qdB (K qes (K qd0 (K qcF (K q8K (K qqP (K qmn (K qnU (K q2r (K q7c (K q8U (K qgf (K qqR (K q3Q (K qnL (K qld (K qiu (K qhl (K q9j (K qb7 (K q7K (K q2B (K qqS (K qfk (K q5Y (K q67 (K qhq (K q0a (K qgb .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qda := g2 2 3 4 7 8 15 (by decide)
abbrev q76 := g1 1 2 4 5 11 (by decide)
abbrev qod := g3 4 13 9 12 5 11 (by decide)
abbrev ql1 := g4 2 14 8 4 9 12 (by decide)
abbrev qqU := R [3864,6622,7134] (K qqj (K qqg (K qqi (K qqf (K qqe (K qqb (K qqd (K qqh (K qqE (K qbj (K q5w (K qbk (K qpT (K qfa (K q7e (K qed (K qnV (K q7g (K qbh (K q5t (K q5m (K qfg (K qes (K qaw (K qpa (K qpF (K qqF (K qqG (K q6J (K qqM (K qaF (K qqT (K qis (K qn5 (K qa8 (K qa7 (K q8c (K qpl (K qq8 (K qat (K qpj (K qnx (K qnA (K qda (K qpM (K qa2 (K qiu (K qhg (K q76 (K q5K (K qbA (K qod (K ql1 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qpR := g4 7 15 14 8 12 13 (by decide)
abbrev q4a := (pk 5 9 10 11 (by decide)).2.2.2.2.1
abbrev q7w := g1 1 2 7 8 9 (by decide)
abbrev qeF := g2 3 7 8 12 13 14 (by decide)
abbrev q6d := g1 0 2 4 5 9 (by decide)
abbrev q6e := g1 0 2 4 5 10 (by decide)
abbrev ql9 := g3 3 9 7 8 4 5 (by decide)
abbrev qbx := g2 0 1 2 7 14 15 (by decide)
abbrev qil := g3 2 9 7 8 3 4 (by decide)
abbrev q6f := g1 0 2 4 6 10 (by decide)
abbrev qgT := g3 1 6 2 4 3 5 (by decide)
abbrev qnH := g4 4 12 7 6 10 11 (by decide)
abbrev qkW := g4 2 14 7 4 9 12 (by decide)
abbrev qqV := R [1162,2905,6622,7134] (K qqv (K qqd (K qqi (K qqg (K qqj (K qqf (K qqc (K qqh (K qqe (K qbj (K qpT (K qbk (K qqE (K qqU (K qpR (K qeO (K qpr (K q5w (K qfa (K q7e (K qed (K qnK (K qpb (K qf5 (K qn1 (K q8Z (K qqz (K q4a (K q3Q (K qem (K q7w (K qnV (K q7g (K qcA (K qg5 (K q3w (K qeF (K q6d (K q6e (K q5K (K ql9 (K qnt (K qbx (K q6J (K qil (K qig (K q8E (K qip (K q6f (K qgT (K qnH (K q7N (K qa7 (K qm0 (K qq8 (K qkW .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qio := g3 2 9 7 8 4 5 (by decide)
abbrev qdJ := g2 2 4 5 6 7 15 (by decide)
abbrev q9T := g1 4 10 12 14 15 (by decide)
abbrev qct := g2 0 3 4 5 6 7 (by decide)
abbrev qpA := g4 6 15 7 9 12 13 (by decide)
abbrev qdp := g2 2 3 6 9 12 14 (by decide)
abbrev q6s := g1 0 3 4 10 11 (by decide)
abbrev q9u := g1 4 5 9 12 13 (by decide)
abbrev q6y := g1 0 3 6 9 10 (by decide)
abbrev qm3 := g3 3 12 6 8 4 10 (by decide)
abbrev qp3 := g3 5 14 6 8 9 12 (by decide)
abbrev qcv := g2 0 3 6 8 14 15 (by decide)
abbrev qqW := R [2228,4575,5532,6622,7134] (K qqh (K qqf (K qqc (K qqg (K qqj (K qqi (K qqv (K qqd (K qqe (K qbk (K qbj (K qpT (K qqU (K qem (K qat (K qqV (K qii (K qio (K qdJ (K q9T (K qqE (K qpR (K qeO (K qpr (K q5w (K qeI (K q70 (K qdB (K qmo (K q72 (K qcA (K qg4 (K qqz (K qfa (K q7e (K qed (K qnK (K qpb (K q9V (K q3L (K q3g (K q6C (K q8B (K q9y (K qqB (K qfn (K qct (K qq8 (K qpA (K qdp (K q6s (K q9u (K q6y (K qm3 (K qp3 (K qcv .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q4W := (pk 7 8 12 13 (by decide)).2.2.2.2.1
abbrev q6k := g1 0 2 7 8 9 (by decide)
abbrev qcn := g2 0 2 7 12 13 14 (by decide)
abbrev qjk := g4 2 12 7 4 5 10 (by decide)
abbrev qqX := R [5532,6622,7134] (K qqc (K qqg (K qqi (K qqe (K qqj (K qbk (K qbj (K qpT (K qqU (K q4W (K qem (K q6k (K qcn (K qqz (K qat (K qqV (K qjk (K q9y (K qqW (K qq2 .nil)))))))))))))))))))) (by decide +kernel)
abbrev q3a := (pk 4 5 9 10 (by decide)).2.1
abbrev q6B := g1 0 4 5 9 10 (by decide)
abbrev q8A := g1 3 4 5 9 10 (by decide)
abbrev qp4 := g3 5 14 6 8 10 12 (by decide)
abbrev qdm := g2 2 3 6 8 14 15 (by decide)
abbrev qm4 := g3 3 12 6 8 4 11 (by decide)
abbrev qqY := R [1163,6622,7134] (K qqh (K qqi (K qqg (K qqc (K qqv (K qqd (K qqe (K qqj (K qqf (K qqX (K qbj (K qpT (K qbk (K qqE (K qqU (K qpR (K qeO (K qpr (K qqz (K q4a (K q5w (K qeI (K q70 (K qdB (K qmo (K q72 (K qcA (K qg4 (K qem (K qfa (K q7e (K qed (K qnV (K qbh (K q5t (K q5m (K qfg (K q9V (K q3L (K qio (K qii (K q3a (K q6B (K q8A (K q9y (K q9z (K qfn (K qd2 (K qq2 (K qp4 (K q6O (K qdm (K qm4 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qm1 := g3 3 12 4 9 5 11 (by decide)
abbrev qqZ := R [6622,7134] (K qqj (K qqe (K qqg (K qqi (K qqh (K qqc (K qqf (K qqE (K qbj (K q5w (K qbk (K qpT (K qfa (K q7e (K qed (K qnV (K q7g (K qeI (K q70 (K qdB (K qmo (K qbh (K q5t (K q5m (K qfg (K qaw (K q4j (K qqU (K qcA (K qem (K qeF (K qpR (K qg5 (K q7w (K qqX (K q5r (K qqY (K q6d (K q5K (K qqV (K ql9 (K qbx (K q9a (K q6J (K qkW (K q2I (K qil (K qm1 (K qim (K q6S .nil)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q5p := (pk 9 10 11 13 (by decide)).1
abbrev q4i := (pk 5 10 12 13 (by decide)).2.2.2.1
abbrev qau := g1 5 10 13 14 15 (by decide)
abbrev q5s := (pk 9 10 13 14 (by decide)).2.2.2.2.1
abbrev qml := g4 3 12 8 4 5 11 (by decide)
abbrev qny := g3 4 12 7 8 5 11 (by decide)
abbrev qmv := g3 3 13 4 9 5 11 (by decide)
abbrev qkX := g4 2 14 7 4 9 13 (by decide)
abbrev qr0 := R [1264,2904,1162,7134] (K qqh (K qqj (K qqi (K qqg (K qqe (K qqc (K qqf (K qbh (K q5p (K qbk (K q5t (K q5m (K qfg (K q4i (K qau (K q5s (K qbj (K q5w (K qpT (K qeI (K q70 (K qdB (K qmo (K q9a (K q2I (K qaw (K q4j (K q76 (K qml (K q6J (K q5K (K qqE (K qfa (K q7e (K qed (K qnV (K q7g (K q7w (K q1B (K qil (K qim (K qny (K q6S (K qpR (K qmv (K qbx (K qkX .nil))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q5i := (pk 8 12 13 15 (by decide)).2.2.1
abbrev q5k := (pk 8 12 14 15 (by decide)).2.2.2.2.2.2.1
abbrev q0G := (pk 1 2 7 8 (by decide)).2.2.1
abbrev qiy := g3 2 10 7 9 3 5 (by decide)
abbrev ql2 := g4 2 14 8 4 9 13 (by decide)
abbrev qr1 := R [591,1682,1265,5053,1717,37,7134] (K qqh (K qqj (K qqe (K qqg (K qqi (K qqf (K qbj (K q5w (K qbk (K qpT (K qem (K qpF (K qqZ (K qqE (K q5i (K q5k (K qfa (K q7e (K qed (K qnV (K q7g (K qcF (K qaw (K qg7 (K q0G (K qiy (K qbA (K q6S (K ql2 (K qmv .nil)))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q7H := g1 1 3 4 9 10 (by decide)
abbrev q0y := (pk 1 2 4 5 (by decide)).2.2.2.1
abbrev q7l := g1 1 2 5 6 11 (by decide)
abbrev q1c := (pk 2 3 5 6 (by decide)).2.2.2.2.2.1
abbrev qlW := g3 3 12 4 8 5 11 (by decide)
abbrev q6G := g1 0 5 6 10 11 (by decide)
abbrev ql5 := g4 2 14 12 4 9 13 (by decide)
abbrev qbE := g2 0 1 2 12 14 15 (by decide)
abbrev qh7 := g4 1 8 2 3 4 7 (by decide)
abbrev qjK := g4 2 12 8 4 7 9 (by decide)
abbrev qe6 := g2 2 4 7 9 13 14 (by decide)
abbrev qmH := g3 3 13 7 9 5 11 (by decide)
abbrev qfS := g4 0 8 2 1 3 4 (by decide)
abbrev qhS := g4 1 12 2 3 7 9 (by decide)
abbrev qft := g3 0 7 1 3 5 6 (by decide)
abbrev qr2 := R [1130,1682,2904,1162,7134] (K qqd (K qqb (K qqj (K qqe (K qqg (K qqi (K qqf (K qqh (K qqo (K qqv (K qbj (K q5w (K qbk (K qpT (K qfa (K q7e (K qed (K qnV (K q7H (K q76 (K qaw (K q4j (K qr0 (K qem (K qny (K qpF (K qpa (K qbh (K q5p (K q5t (K q5m (K qfg (K q4i (K qau (K q5s (K qba (K q4K (K qnM (K q0y (K q7l (K q5K (K qqZ (K qqE (K q5i (K q5k (K q7g (K q1c (K q6S (K qlf (K qlW (K qm1 (K qmv (K q6G (K q8c (K qei (K ql2 (K ql5 (K qgZ (K qaJ (K qbA (K qbE (K qh7 (K q8K (K qjK (K qe6 (K qcq (K qmH (K qfS (K qhS (K qft .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q6r := g1 0 3 4 9 10 (by decide)
abbrev qjy := g4 2 12 8 3 5 11 (by decide)
abbrev qmD := g3 3 13 6 9 5 11 (by decide)
abbrev qie := g4 2 7 4 3 5 6 (by decide)
abbrev qfU := g4 0 8 2 3 4 7 (by decide)
abbrev qhd := g3 1 9 2 8 3 6 (by decide)
abbrev qhe := g3 1 9 2 8 3 7 (by decide)
abbrev qmI := g3 3 13 7 9 6 11 (by decide)
abbrev qr3 := R [1719,1131,1682,3386,2289,3892,3414,5053,7134] (K qqd (K qqh (K qqj (K qqe (K qqg (K qqi (K qqv (K qbj (K q5w (K qbk (K qpT (K qfa (K q7e (K qed (K qnV (K q7H (K q6r (K qba (K q4K (K qnM (K qes (K qaw (K q4j (K q2A (K qjy (K qlW (K qmD (K qlf (K qie (K qcq (K qcP (K q6G (K qfU (K qfS (K qhd (K q8K (K qft (K q5Y (K qe6 (K qhe (K qmI .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qlX := g3 3 12 4 8 6 10 (by decide)
abbrev qr4 := R [80,3417,39,617,3414,1265,2328] (K qqt (K q0k (K qfS (K qfH (K qlX (K q7R .nil)))))) (by decide +kernel)
abbrev qhc := g3 1 9 2 8 3 5 (by decide)
abbrev qjA := g4 2 12 8 3 6 10 (by decide)
abbrev qfo := g3 0 6 2 4 1 3 (by decide)
abbrev qr5 := R [592,1718,1133,1131,1682,2261,2289,1265,1715,7134] (K qqd (K qqb (K qqh (K qqj (K qqe (K qqg (K qqi (K qqv (K qbj (K q5w (K qbk (K qpT (K qfa (K q7e (K qed (K qnV (K q7H (K qem (K qpF (K qpa (K qba (K q4K (K qnM (K qbh (K q5t (K q5m (K qfg (K qes (K qcF (K qh7 (K qhc (K q8K (K q7K (K q5V (K qlf (K qie (K qa8 (K qgf (K qr4 (K qcq (K qjJ (K qjA (K qfo (K q7R .nil)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qr6 := R [2772,2291,1304,1718,1133,590,2261,3414,7134] (K qqg (K qqe (K qqj (K qqi (K qqh (K qqv (K qbk (K qbh (K q5t (K q5m (K qfg (K qbj (K qcF (K qa8 (K q8c (K q90 (K qjJ (K qjA (K qgZ (K qh2 (K q7R (K qgf (K q5V (K qfo .nil)))))))))))))))))))))))) (by decide +kernel)
abbrev qpm := g3 6 14 7 8 10 13 (by decide)
abbrev qnY := g3 4 13 6 10 5 11 (by decide)
abbrev qpk := g3 6 14 7 8 9 13 (by decide)
abbrev q7x := g1 1 2 7 9 10 (by decide)
abbrev q1a := (pk 2 3 5 6 (by decide)).1
abbrev qby := g2 0 1 2 8 12 13 (by decide)
abbrev ql4 := g4 2 14 8 7 9 13 (by decide)
abbrev qo4 := g3 4 13 7 9 5 11 (by decide)
abbrev q2q := (pk 3 4 7 9 (by decide)).2.2.1
abbrev qhn := g3 1 10 2 7 3 5 (by decide)
abbrev qjS := g4 2 12 8 7 10 11 (by decide)
abbrev qr7 := R [1682,2904,1162,7134] (K qqx (K qqv (K qqd (K qqw (K qqf (K qqb (K qqe (K qqj (K qqi (K qqg (K qqh (K q76 (K qaw (K qbk (K qbh (K q5t (K q5m (K qfg (K q4i (K qau (K q9a (K qbj (K qpT (K qr0 (K qem (K qqZ (K qqE (K q5i (K q5k (K qeI (K q70 (K qdB (K q4j (K qml (K q6J (K q5w (K qpa (K qqN (K qqI (K qpm (K qnY (K q5p (K q5s (K qpk (K qny (K qpF (K qmo (K q2I (K qfa (K q7e (K qed (K qec (K qn6 (K qaN (K qnO (K q2E (K qba (K q4K (K qnM (K q0y (K q7l (K q5K (K qnV (K qr1 (K q7x (K qr2 (K q1a (K qr3 (K qr5 (K qby (K qbA (K ql4 (K qo4 (K q2q (K qr6 (K qlf (K q7K (K qgX (K qhn (K qjL (K qjS (K q8M .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q74 := g1 1 2 4 5 9 (by decide)
abbrev qnQ := g4 4 12 8 5 9 10 (by decide)
abbrev q6u := g1 0 3 5 6 11 (by decide)
abbrev qg0 := g3 0 9 2 8 3 5 (by decide)
abbrev qr8 := R [2773,1131,2904,1162,7134] (K qqx (K qqv (K qqw (K qqf (K qqi (K qqg (K qqj (K qqe (K qqd (K qqh (K qbj (K qcF (K q5K (K qbk (K qbh (K q5t (K q5m (K qfg (K q9a (K q5w (K qpT (K qr0 (K qem (K qpF (K qiy (K qg7 (K qeI (K q70 (K qdB (K qmo (K q2I (K qfa (K q7e (K qed (K qec (K qn6 (K qaN (K qnO (K q2E (K qaw (K q4j (K q76 (K qml (K q6J (K q74 (K qnQ (K qba (K q4K (K qnM (K qes (K q3Q (K qn5 (K qit (K qis (K q6u (K q7K (K qg0 (K qgX (K qhn (K qcq (K qjL (K qjS (K q8M .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q2v := (pk 3 4 8 9 (by decide)).2.1
abbrev q2p := (pk 3 4 7 8 (by decide)).2.2.2.2.2.2.1
abbrev qnX := g3 4 13 6 9 5 11 (by decide)
abbrev qir := g4 2 9 8 3 4 6 (by decide)
abbrev q2l := (pk 3 4 6 9 (by decide)).2.1
abbrev q2C := (pk 3 5 6 11 (by decide)).2.2.2.2.2.2.2
abbrev q6V := g1 1 2 3 6 11 (by decide)
abbrev qg8 := g4 0 9 8 1 3 4 (by decide)
abbrev qg9 := g4 0 9 8 1 3 6 (by decide)
abbrev qdw := g2 2 3 7 9 13 14 (by decide)
abbrev qfT := g4 0 8 2 1 3 7 (by decide)
abbrev q7T := g1 1 3 7 9 10 (by decide)
abbrev qr9 := R [1718,2904,1162,7134] (K qqd (K qqb (K qqj (K qqe (K qqg (K qqi (K qqh (K qqf (K qqv (K q76 (K qaw (K q4j (K qbk (K qbj (K qpT (K qr0 (K qem (K qny (K qeI (K qr7 (K q2v (K q2p (K qes (K q70 (K qdB (K qml (K q6J (K qbh (K q5p (K q5t (K q5m (K qfg (K q4i (K qau (K q5s (K q9a (K qqZ (K qqE (K q5i (K q5k (K q5w (K qpa (K qqN (K qqI (K qpk (K qnX (K qir (K q2l (K qpF (K q5K (K qba (K q4K (K qfa (K q7e (K qed (K qnM (K qcF (K q2C (K q6S (K q6V (K qiy (K qg7 (K qr8 (K qa8 (K q8c (K q90 (K qh2 (K q5V (K qg8 (K qg9 (K qh0 (K q7R (K qis (K qjA (K qo4 (K qcq (K qdw (K qfT (K q7T .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qfD := g3 0 7 3 4 5 6 (by decide)
abbrev q5Q := g1 0 1 3 4 5 (by decide)
abbrev qra := R [1305,173,1777,1683,1135,3892,5053,2231,7134] (K qqg (K qqj (K qqe (K qqi (K qqf (K qqv (K qbk (K qbj (K qpT (K qeI (K q70 (K qdB (K qaw (K q4j (K qml (K q6J (K qes (K qcq (K qcP (K qfZ (K qhb (K qfD (K q5Q (K qis (K qfT (K qo4 (K q7T (K qdw .nil)))))))))))))))))))))))))))) (by decide +kernel)
abbrev qp0 := g3 5 13 10 12 6 7 (by decide)
abbrev qaU := g1 6 7 13 14 15 (by decide)
abbrev qjw := g4 2 12 8 3 4 9 (by decide)
abbrev qnB := g3 4 12 7 9 5 11 (by decide)
abbrev qmp := g3 3 13 4 7 5 11 (by decide)
abbrev ql0 := g4 2 14 8 4 7 13 (by decide)
abbrev qrb := R [2772,2904,1162,7134] (K qqb (K qqf (K qqj (K qqe (K qqg (K qqi (K qqh (K qqv (K qr9 (K q76 (K qaw (K q4j (K qbk (K qbj (K qpT (K qr0 (K qem (K qny (K qeI (K qr7 (K q2v (K q2p (K qbh (K q5t (K q5m (K qfg (K q9a (K qqZ (K qqE (K q5i (K q5k (K q70 (K qdB (K qml (K q6J (K q5w (K qpa (K qqN (K qqI (K qpF (K q5p (K q4i (K qau (K q5s (K qp0 (K qaU (K q5K (K qes (K q6G (K q8c (K qgZ (K qra (K qjw (K qod (K qpK (K qnB (K qis (K qmp (K qh0 (K ql0 (K qhb (K qbA .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q8i := g1 1 5 10 12 13 (by decide)
abbrev q0Y := (pk 1 5 9 10 (by decide)).2.2.2.1
abbrev qdj := g2 2 3 4 8 14 15 (by decide)
abbrev qoJ := g4 4 14 8 7 10 13 (by decide)
abbrev qmJ := g3 3 13 7 10 5 11 (by decide)
abbrev qjC := g4 2 12 8 3 7 10 (by decide)
abbrev qfY := g3 0 9 2 8 1 5 (by decide)
abbrev qrc := R [2904,1162,7134] (K qqx (K qqv (K qqh (K qqg (K qqj (K qqi (K qqf (K qqb (K qqe (K qqd (K qbk (K qbj (K qpT (K qeI (K q70 (K qdB (K qaw (K q4j (K q76 (K qml (K q6J (K qfa (K q7e (K qed (K qbh (K q5t (K q5m (K q74 (K qnQ (K qqZ (K qqE (K q5i (K q5k (K qfg (K qec (K qn6 (K qaN (K qba (K q4K (K qnM (K qes (K q5w (K q4i (K q8i (K qau (K q0Y (K qr0 (K qem (K qpa (K qpF (K qqN (K qr7 (K q2v (K qdj (K qr9 (K q2A (K qrb (K q3Q (K qn5 (K qis (K qld (K qoJ (K qmJ (K qjC (K qcq (K qcP (K qfY (K qhg (K q67 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qfC := g3 0 7 3 4 1 5 (by decide)
abbrev qrd := R [104,43,1678,7134] (K qqx (K qqv (K qqd (K qqw (K qqh (K qqg (K qqj (K qqe (K qqi (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K qbh (K q5t (K q5m (K qfg (K qec (K qn6 (K qaN (K qnO (K q5w (K qfC (K q6q (K q8f (K qnU .nil)))))))))))))))))))))))))))) (by decide +kernel)
abbrev qiq := g3 2 9 7 8 5 6 (by decide)
abbrev q2K := (pk 3 6 9 10 (by decide)).2.1
abbrev q0e := (pk 0 2 4 8 (by decide)).2.2.1
abbrev qre := R [1305,2773,1162,7134] (K qqc (K qqd (K qqh (K qqi (K qqf (K qqg (K qqj (K qqe (K qbj (K qes (K qbk (K qpT (K qeI (K q70 (K qdB (K qaw (K q4j (K q76 (K qml (K q6J (K q5w (K qba (K q4K (K qfa (K q7e (K qed (K qnM (K q0y (K q7l (K qbh (K q5t (K q5m (K q74 (K qnQ (K q3Q (K qiq (K qem (K qpF (K qn5 (K qis (K qmo (K qfg (K qnL (K q9j (K q2K (K qnV (K qcq (K qcP (K q0e (K qhd (K qhg (K q67 (K qrd (K qfZ (K qlf (K q7K (K q2B (K qfk (K q5Y .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q03 := (pk 0 1 2 8 (by decide)).2.2.2.2.1
abbrev qrf := R [80,1750,619,1747,1162,5499] (K qqj (K qqe (K qqh (K q5K (K qfa (K q7e (K qes (K q03 (K q0e (K qhd (K qfk (K q5Y .nil)))))))))))) (by decide +kernel)
abbrev q97 := g1 3 5 7 10 11 (by decide)
abbrev qrg := R [1166,619,7134] (K qqx (K qqv (K qqd (K qqw (K qqg (K qqj (K qqe (K qqi (K qqh (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K qbh (K q5t (K q5m (K qfg (K qec (K qn6 (K qaN (K qnO (K q5w (K q7c (K qgX (K qnU (K q97 .nil)))))))))))))))))))))))))))) (by decide +kernel)
abbrev qiB := g3 2 10 7 9 5 6 (by decide)
abbrev qho := g3 1 10 2 7 3 6 (by decide)
abbrev qrh := R [1708,2773,1162,7134] (K qqx (K qqv (K qqf (K qqc (K qqd (K qqi (K qqh (K qqg (K qqj (K qqe (K qre (K qbj (K qcF (K q5K (K qba (K q4K (K qbk (K qpT (K qfa (K q7e (K qed (K qnM (K q0y (K q7l (K q5w (K qbh (K q5t (K q5m (K q74 (K qnQ (K q3Q (K qiq (K qem (K qpF (K qiB (K qg7 (K qes (K qeI (K q70 (K qdB (K qaw (K q4j (K q76 (K qml (K q6J (K qn5 (K qis (K qfg (K qnL (K q9j (K qec (K qn6 (K qaN (K q7K (K q2B (K qrg (K qgf (K qjL (K qfk (K q8M (K q5Y (K qjS (K qho .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q3V := (pk 5 6 10 11 (by decide)).2.2.1
abbrev q4J := (pk 6 10 12 13 (by decide)).2.2.2.1
abbrev qb8 := g1 6 10 13 14 15 (by decide)
abbrev qle := g3 3 10 4 8 5 6 (by decide)
abbrev qri := R [2773,1162,7134] (K qqx (K qqv (K qqh (K qqg (K qqj (K qqi (K qqc (K qqe (K qqd (K qqf (K qbk (K qbj (K qpT (K qeI (K q70 (K qdB (K qaw (K q4j (K q76 (K qml (K q6J (K qba (K q4K (K qfa (K q7e (K qed (K qnM (K q0y (K q7l (K qbh (K q5t (K q5m (K q74 (K qnQ (K qqZ (K qqE (K q5i (K q5k (K qfg (K qec (K qn6 (K qaN (K qes (K q5w (K q3Q (K q3V (K qnL (K qiq (K qqN (K q4J (K qem (K qb8 (K qpF (K qn5 (K qis (K qre (K qjC (K qrh (K qle (K qit (K qld (K qdj (K q6S (K qoJ (K qmJ .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qrj := R [1305,3898,617,1681,173,618,7134] (K qqi (K qqg (K qqj (K qqe (K qqv (K qbj (K qes (K qpT (K qbk (K qaw (K qcq (K qcP (K qfS (K q5V (K qft (K qmH (K qhe .nil))))))))))))))))) (by decide +kernel)
abbrev qnR := g4 4 12 8 5 10 11 (by decide)
abbrev q5j := (pk 8 12 13 15 (by decide)).2.2.2.2.1
abbrev q1C := (pk 2 4 7 9 (by decide)).2.2.2.2.2.2.1
abbrev q3h := (pk 4 6 7 9 (by decide)).1
abbrev q3q := (pk 4 7 8 9 (by decide)).2.1
abbrev q3v := (pk 4 7 8 12 (by decide)).2.2.2.2.1
abbrev qlV := g3 3 12 4 8 5 10 (by decide)
abbrev qq9 := g3 9 15 13 14 10 11 (by decide)
abbrev qdi := g2 2 3 4 8 13 15 (by decide)
abbrev qoj := g4 4 13 8 5 6 7 (by decide)
abbrev qfp := g3 0 6 2 4 1 5 (by decide)
abbrev q69 := g1 0 1 5 10 11 (by decide)
abbrev qhL := g3 1 12 2 8 5 10 (by decide)
abbrev qrk := R [2291,1709,1162,7134] (K qqg (K qqj (K qqi (K qqu (K qqb (K qqh (K qqe (K qqd (K qqv (K qqf (K qbk (K qbh (K q5t (K q5m (K qfg (K qri (K qa8 (K qrc (K qbj (K qpT (K qeI (K q70 (K qdB (K qaw (K q4j (K q76 (K qml (K q6J (K qfa (K q7e (K qed (K q5w (K q75 (K qnR (K q5K (K qqZ (K qqE (K q5i (K q5k (K q5j (K qnV (K q7g (K qes (K qcF (K q1C (K q3h (K q3q (K qis (K qg7 (K qir (K q3v (K qh2 (K qpa (K q7N (K q6G (K q8c (K qa7 (K q8G (K qlV (K qgZ (K qh0 (K qq9 (K qdi (K qgf (K qe6 (K qoj (K qaU (K qrj (K qjJ (K qjx (K qfp (K q6S (K q69 (K qmp (K qhL (K ql0 (K qbA .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qrl := R [1678,2290,7134] (K qqh (K qqg (K qqj (K qqi (K qqc (K qqe (K qbk (K qbj (K qpT (K qfa (K q7e (K qed (K q5w (K q8J (K q8K (K q3v (K qpF .nil))))))))))))))))) (by decide +kernel)
abbrev q7b := g1 1 2 4 7 9 (by decide)
abbrev qiW := g3 2 12 7 8 5 10 (by decide)
abbrev qrm := R [1304,3864,1709,1162,7134] (K qqf (K qqj (K qqe (K qqb (K qqg (K qqi (K qqh (K qbj (K q5w (K qpa (K qes (K qbk (K qpT (K qeI (K q70 (K qdB (K qaw (K q4j (K q76 (K qml (K q6J (K qri (K qa7 (K qq9 (K qrk (K q7b (K qqZ (K qqE (K q5i (K q5k (K q75 (K qrc (K qnx (K qe2 (K qpk (K qnX (K qir (K q8G (K qnB (K qpK (K qod (K qfa (K q7e (K qed (K qnR (K q0y (K q7r (K qiW (K qpF (K qrl (K qo4 (K qbh (K q5t (K q5m (K qfg (K qa8 (K q5K (K qnV (K qjJ (K qjw (K qgT (K q7H (K q7N (K qh7 (K qr1 (K qbA (K q7x (K ql4 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q17 := (pk 2 3 4 7 (by decide)).1
abbrev q2o := (pk 3 4 7 8 (by decide)).2.2.2.2.1
abbrev qrn := R [3864,1709,1162,7134] (K qqh (K qqg (K qqj (K qqi (K qqf (K qqb (K qqe (K qrk (K qrl (K qbk (K qbj (K qpT (K qeI (K q70 (K qdB (K qaw (K q4j (K q76 (K qml (K q6J (K q7b (K q17 (K qri (K qrc (K q75 (K q5w (K qfa (K q7e (K qed (K qnV (K qpa (K qpF (K qnx (K q6G (K qa7 (K q2o (K qq9 (K qrm (K qcq (K qra (K qfU (K q6r .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qnu := g3 4 12 6 8 5 11 (by decide)
abbrev q7M := g1 1 3 5 9 10 (by decide)
abbrev qro := R [1709,1162,7134] (K qqg (K qqj (K qqi (K qqd (K qqv (K qqh (K qqc (K qqe (K qqf (K qri (K qbk (K qbj (K qpT (K qeI (K q70 (K qdB (K qaw (K q4j (K q76 (K qml (K q6J (K qfa (K q7e (K qed (K qbh (K q5t (K q5m (K q74 (K qnQ (K q5K (K qqE (K q5w (K qnV (K q7g (K qnK (K qpb (K qrn (K qcA (K qem (K qpR (K q3w (K qg5 (K q7w (K qil (K qeO (K qbx (K qpr (K qnu (K qig (K q8E (K qip (K q6f (K qgT (K qnH (K q7M (K qa7 (K qim (K qq9 (K q6S (K qkX (K qmv .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qrp := R [1162,7134] (K qqj (K qqv (K qqd (K qqe (K qqg (K qqi (K qqh (K qqc (K qqb (K qbj (K q5w (K qbk (K qpT (K qfa (K q7e (K qed (K qnK (K qpb (K qba (K q4K (K qnM (K q0y (K q7l (K qri (K qro (K q8Z (K q90 (K qiq (K qpa (K qem .nil)))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q3S := (pk 5 6 9 10 (by decide)).2.2.2.2.2.1
abbrev qje := g4 2 12 7 3 6 9 (by decide)
abbrev qmC := g3 3 13 6 9 4 11 (by decide)
abbrev q1e := (pk 2 3 6 8 (by decide)).2.2.2.2.2.2.1
abbrev qkY := g4 2 14 7 6 9 13 (by decide)
abbrev qfV := g4 0 8 7 1 2 6 (by decide)
abbrev q7u := g1 1 2 6 9 10 (by decide)
abbrev qrq := R [3865,7134] (K qqh (K qqj (K qqg (K qqi (K qqc (K qqv (K qqd (K qqe (K qqf (K qbj (K q5w (K qbk (K qpT (K qfa (K q7e (K qed (K qnK (K qpb (K qes (K qrp (K qiu (K q3S (K qdI (K qpr (K qqE (K qeI (K q70 (K qdB (K qmo (K q72 (K qnV (K q9V (K q3L (K q4W (K qcA (K qem (K qpR (K qqz (K qg4 (K q6k (K q7w (K qio (K qcn (K q3a (K q6B (K q8A (K q9y (K qqB (K qfn (K qd2 (K qq9 (K qje (K q6O (K q5F (K qm4 (K qmC (K qbx (K q1e (K qkY (K qfV (K q7u .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q1j := (pk 2 3 7 8 (by decide)).2.2.2.2.2.2.1
abbrev qrr := R [1264,7134] (K qqh (K qqj (K qqe (K qqg (K qqi (K qqc (K qqf (K qqv (K qqd (K qrq (K qbj (K q5w (K qbk (K qpT (K qfa (K q7e (K qed (K qnK (K qpb (K qes (K qrp (K qiu (K q3S (K qeI (K q70 (K q9V (K q3L (K q1j (K qio (K qm8 (K q8A (K q6O (K qd2 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qiA := g3 2 10 7 9 4 5 (by decide)
abbrev q3R := (pk 5 6 9 10 (by decide)).2.2.2.1
abbrev q1r := (pk 2 4 5 6 (by decide)).2.2.1
abbrev q9s := g1 3 11 13 14 15 (by decide)
abbrev q0H := (pk 1 2 7 8 (by decide)).2.2.2.2.1
abbrev q5J := g1 0 1 2 3 11 (by decide)
abbrev qjG := g4 2 12 8 4 5 10 (by decide)
abbrev qjH := g4 2 12 8 4 5 11 (by decide)
abbrev q6n := g1 0 3 4 5 11 (by decide)
abbrev qfE := g4 0 7 1 3 4 6 (by decide)
abbrev qfl := g3 0 6 1 2 3 4 (by decide)
abbrev q0b := (pk 0 1 7 8 (by decide)).2.2.1
abbrev qjX := g3 2 13 6 10 3 11 (by decide)
abbrev qbP := g2 0 1 8 12 13 14 (by decide)
abbrev qi1 := g4 1 12 8 2 6 10 (by decide)
abbrev qrs := R [591,1674,7134] (K qqv (K qqh (K qqj (K qqd (K qqe (K qqg (K qqi (K qqf (K qqu (K qqb (K qbj (K q5w (K qrq (K qpF (K qrp (K qba (K q4K (K qbk (K qpT (K qfa (K q7e (K qed (K qnM (K qpa (K q3W (K q8B (K qiA (K qrr (K qbh (K q5t (K q5m (K qfg (K qnK (K qpb (K qes (K qiu (K q3R (K qa8 (K q1r (K qqZ (K qqE (K q5i (K q5k (K qcF (K qaw (K q4j (K q9s (K qg7 (K qcM (K q0G (K q0H (K q5J (K qcP (K qjG (K qjH (K qjJ (K q4i (K q6n (K q8G (K qau (K qfE (K qfl (K qpm (K q0b (K qjX (K qbP (K qi1 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q7A := g1 1 3 4 5 11 (by decide)
abbrev qh1 := g4 1 7 2 3 4 6 (by decide)
abbrev qrt := R [1304,1674,7134] (K qqh (K qqv (K qqd (K qqe (K qqj (K qqb (K qqg (K qqi (K qqu (K qrs (K qbj (K q5w (K qrq (K qpa (K qbk (K qbh (K q5t (K q5m (K qfg (K qpT (K qfa (K q7e (K qed (K qnK (K qpb (K qes (K qrp (K qiu (K q3R (K qa8 (K q1r (K qaw (K q4j (K qjH (K qjJ (K q7A (K q8G (K qh1 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q2j := (pk 3 4 5 11 (by decide)).2.2.2.2.2.1
abbrev qru := R [2230,1674,7134] (K qqb (K qqh (K qqv (K qqd (K qqg (K qqj (K qqe (K qqi (K qbk (K qbj (K qpT (K qrt (K qcq (K q5w (K qfa (K q7e (K qed (K qnK (K qpb (K qes (K qrp (K qiu (K q8Z (K qrs (K qh2 (K qrr (K qrq (K qpa (K qbh (K q5t (K q5m (K qfg (K q3R (K qa8 (K q2j (K q7A (K q5V (K qr4 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q6F := g1 0 5 6 9 10 (by decide)
abbrev qic := g4 2 7 3 4 5 6 (by decide)
abbrev q12 := (pk 2 3 4 5 (by decide)).1
abbrev qrv := R [1129,7134] (K qqh (K qqj (K qqg (K qqi (K qqe (K qqd (K qqv (K qqb (K qrr (K qbj (K q5w (K qbk (K qpT (K qfa (K q7e (K qed (K qnK (K qpb (K qes (K qrp (K qiu (K q3R (K qrq (K qpa (K qa7 (K qq9 (K qba (K q4K (K qnM (K q3W (K qpF (K qbh (K q5t (K q5m (K qfg (K qa8 (K q8Z (K q6F (K qic (K qqZ (K qqE (K q5i (K q5k (K qnV (K qaw (K q4j (K qd2 (K q12 (K qrs (K qh2 (K q7N (K qrt (K qqI (K qcq (K qpk (K q0k (K qqH (K qru (K qny (K qra (K q7H (K qr3 (K qr4 (K q5V .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q15 := (pk 2 3 4 6 (by decide)).2.2.2.2.2.1
abbrev qmm := g4 3 12 8 4 6 10 (by decide)
abbrev q85 := g1 1 4 6 10 11 (by decide)
abbrev q13 := (pk 2 3 4 5 (by decide)).2.2.2.2.2.1
abbrev qfR := g4 0 8 2 1 2 7 (by decide)
abbrev qfI := g4 0 7 2 1 4 6 (by decide)
abbrev q63 := g1 0 1 4 5 11 (by decide)
abbrev qrw := R [80,7134] (K qqh (K qqf (K qqj (K qqe (K qqb (K qqg (K qqi (K qqu (K qqd (K qqv (K qbj (K q5w (K qrq (K qpa (K qbk (K qpT (K qeI (K q70 (K qdB (K qbh (K q5t (K q5m (K qfg (K qfa (K q7e (K qed (K qnK (K qpb (K qes (K qrp (K qiu (K q3R (K qa8 (K q1r (K qrv (K q15 (K qmm (K q85 (K qaw (K q4j (K q13 (K qml (K q5F (K qrr (K q0k (K qfR (K qfI (K qh3 (K q63 .nil))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q0t := (pk 1 2 3 4 (by decide)).2.2.2.2.2.1
abbrev qli := g3 3 10 7 9 4 5 (by decide)
abbrev q07 := (pk 0 1 3 4 (by decide)).2.2.2.1
abbrev qgd := g4 0 9 8 2 3 7 (by decide)
abbrev qfm := g3 0 6 2 3 1 4 (by decide)
abbrev qrx := R [650,7134] (K qqb (K qqh (K qqv (K qqd (K qqf (K qqg (K qqj (K qqe (K qqi (K qbk (K qbj (K qpT (K qrw (K qcq (K qrv (K q6O (K q9V (K q5w (K qfa (K q7e (K qed (K qnK (K qpb (K qes (K qrp (K qiu (K q3R (K qrq (K qpa (K qa7 (K qq9 (K qic (K qqZ (K qqE (K q5i (K q5k (K q3L (K qm8 (K qdv (K qpk (K qmC (K qeI (K q70 (K qdB (K qbh (K q5t (K q5m (K qfg (K qa8 (K q1r (K q15 (K qmm (K q85 (K qaw (K q4j (K q13 (K qml (K q0t (K qba (K q4K (K qnM (K q3W (K qpF (K qcF (K q7Z (K q63 (K qli (K q07 (K qgd (K qg9 (K qfm (K q7R (K qjA .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qmM := g3 3 13 10 12 4 11 (by decide)
abbrev q1f := (pk 2 3 6 9 (by decide)).2.2.2.2.2.2.1
abbrev qg6 := g4 0 9 8 1 2 6 (by decide)
abbrev q7v := g1 1 2 6 10 11 (by decide)
abbrev qgS := g3 1 6 2 3 4 5 (by decide)
abbrev q1g := (pk 2 3 6 10 (by decide)).1
abbrev qjz := g4 2 12 8 3 6 9 (by decide)
abbrev qiY := g3 2 12 7 9 3 10 (by decide)
abbrev qry := R [7134] (K qqg (K qqi (K qqh (K qqj (K qqe (K qqb (K qqf (K qqd (K qqv (K q9V (K qbh (K qbj (K qbk (K q3L (K q5t (K q5w (K qpT (K qcF (K qes (K qeI (K qfa (K q5m (K q70 (K q7e (K qfg (K qdB (K qed (K qmo (K qnK (K q72 (K qpb (K qqE (K q5i (K qqZ (K q5k (K qrp (K qic (K qiu (K q3R (K qrq (K qpa (K qa7 (K qq9 (K qrr (K qrv (K q6O (K q5F (K qm8 (K qmM (K qdv (K qpk (K qmC (K q1f (K qg6 (K q7v (K qrw (K qcq (K qrx (K qgS (K qh3 (K q1g (K qjz (K qg7 (K qbs (K qiY (K qa2 (K qpM .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q4x := (pk 6 9 10 11 (by decide)).2.2.2.2.1
abbrev q7Q := g1 1 3 6 9 10 (by decide)
abbrev qrz := R [620,3417,4507,3414,37,1133,591] (K qqe (K qqc (K q4x (K q7Q (K q7R (K qin (K qjA (K q0G (K qby .nil))))))))) (by decide +kernel)
abbrev qcG := g2 0 8 12 13 14 15 (by decide)
abbrev qpO := g4 7 15 8 12 13 14 (by decide)
abbrev qgH := g4 0 12 8 1 2 7 (by decide)
abbrev qk9 := g3 2 13 7 12 5 10 (by decide)
abbrev qrA := R [6589,3870,2907,1205,4507,37,591] (K qry (K qcG (K qpO (K qgH (K qk9 .nil))))) (by decide +kernel)
abbrev qpX := g4 8 14 13 9 10 11 (by decide)
abbrev qcL := g2 1 2 7 8 13 14 (by decide)
abbrev q9U := g1 4 11 12 13 14 (by decide)
abbrev qq5 := g3 9 14 12 13 10 11 (by decide)
abbrev qpd := g3 6 13 7 8 9 12 (by decide)
abbrev qrB := R [1265,1746,2907,1205,4507,5501,1128,591] (K qqf (K qqj (K qqi (K qqe (K qqb (K qpX (K q5F (K q6O (K qcL (K qbs (K qrA (K q9U (K qq5 (K qm5 (K qpd .nil))))))))))))))) (by decide +kernel)
abbrev qk1 := g3 2 13 7 8 5 10 (by decide)
abbrev q4Y := (pk 7 8 13 14 (by decide)).2.2.2.2.1
abbrev qcC := g2 0 7 8 13 14 15 (by decide)
abbrev qco := g2 0 2 7 13 14 15 (by decide)
abbrev qiX := g3 2 12 7 8 6 10 (by decide)
abbrev qfe := g2 7 8 12 13 14 15 (by decide)
abbrev qm2 := g3 3 12 5 9 4 11 (by decide)
abbrev qkh := g4 2 13 7 5 9 12 (by decide)
abbrev qrC := R [1264,1233,2907,1131,3417,1203,1205,4507,5501,3414,79,37,1687] (K qqj (K qqc (K qry (K qqi (K qqe (K qpX (K qim (K qk1 (K q4Y (K qcC (K qco (K qfV (K q7v (K qiX (K qfe (K q9U (K qq5 (K qm2 (K qkh .nil))))))))))))))))))) (by decide +kernel)
abbrev q02 := (pk 0 1 2 7 (by decide)).2.2.2.2.1
abbrev q8s := g1 2 3 5 10 11 (by decide)
abbrev q9b := g1 3 5 10 13 14 (by decide)
abbrev qk2 := g3 2 13 7 9 5 10 (by decide)
abbrev qjV := g3 2 13 6 8 5 10 (by decide)
abbrev qfQ := g4 0 8 1 1 2 7 (by decide)
abbrev qpN := g4 7 15 8 9 13 14 (by decide)
abbrev qbQ := g2 0 1 8 13 14 15 (by decide)
abbrev qi9 := g4 1 13 8 3 6 9 (by decide)
abbrev qa4 := g1 5 6 9 13 14 (by decide)
abbrev qrD := R [1716,621,3417,3354,5564,1266,1203,1205,4507,2902,5501,3414,2770,1128,591] (K qqf (K qqj (K qqe (K qry (K qpX (K q5F (K q02 (K q6O (K q8s (K q9b (K qk2 (K qjV (K qrC (K qbs (K qfQ (K qrB (K qpN (K qbQ (K qi9 (K qa4 .nil)))))))))))))))))))) (by decide +kernel)
abbrev qcE := g2 0 8 9 10 11 12 (by decide)
abbrev qcj := g2 0 2 7 8 12 13 (by decide)
abbrev qpt := g3 6 15 7 8 10 13 (by decide)
abbrev q9B := g1 4 5 10 13 15 (by decide)
abbrev qrE := R [1265,621,3419,1205,4507,5501,5497,2770,1128,591,1163] (K qqj (K qqf (K qqe (K qqb (K qry (K q5F (K qcE (K qg7 (K qpX (K q02 (K qcj (K qbs (K qfQ (K qpF (K qpt (K qbQ (K qiA (K q9B (K qk2 (K qrB (K qpN (K qi9 (K qa4 .nil))))))))))))))))))))))) (by decide +kernel)
abbrev q30 := (pk 4 5 6 11 (by decide)).2.2.1
abbrev q9D := g1 4 5 11 13 14 (by decide)
abbrev q3Y := (pk 5 6 11 13 (by decide)).2.2.2.2.2.1
abbrev q4E := (pk 6 10 11 13 (by decide)).2.2.2.2.2.1
abbrev qne := g4 4 11 5 5 6 7 (by decide)
abbrev qaQ := g1 6 7 11 13 14 (by decide)
abbrev qbt := g2 0 1 2 7 11 13 (by decide)
abbrev q1k := (pk 2 3 7 11 (by decide)).2.2.2.2.1
abbrev qlO := g4 3 11 7 8 9 10 (by decide)
abbrev qdC := g2 2 3 8 13 14 15 (by decide)
abbrev qmR := g4 3 13 8 9 10 11 (by decide)
abbrev qpz := g4 6 15 7 8 13 14 (by decide)
abbrev qff := g2 8 9 10 11 14 15 (by decide)
abbrev q9E := g1 4 5 11 14 15 (by decide)
abbrev q5q := (pk 9 10 11 13 (by decide)).2.2.1
abbrev qfh := g2 8 9 10 13 14 15 (by decide)
abbrev q9C := g1 4 5 11 12 13 (by decide)
abbrev q3X := (pk 5 6 11 12 (by decide)).2.2.2.2.2.1
abbrev q4C := (pk 6 10 11 12 (by decide)).2.2.2.2.2.1
abbrev q6M := g1 1 2 3 4 9 (by decide)
abbrev qlK := g4 3 11 7 4 9 10 (by decide)
abbrev qiO := g4 2 11 7 8 9 10 (by decide)
abbrev q2P := (pk 3 7 8 13 (by decide)).2.1
abbrev qn0 := g3 3 14 7 13 5 11 (by decide)
abbrev q9A := g1 4 5 10 13 14 (by decide)
abbrev qmF := g3 3 13 7 8 5 11 (by decide)
abbrev qm6 := g3 3 12 6 9 5 11 (by decide)
abbrev qki := g4 2 13 7 6 9 12 (by decide)
abbrev qrF := R [3417,3419,1203,5501,3414,1128,1133,591,2230] (K qqi (K qqh (K qqv (K qqj (K qqg (K qqd (K qqc (K qqf (K qry (K qqe (K q30 (K q9D (K q3Y (K q4E (K q76 (K qic (K qne (K qaQ (K q5F (K qbt (K q1k (K qlO (K q70 (K qpX (K qdC (K qmR (K qdJ (K qpz (K qff (K q9E (K q5q (K qfh (K q9C (K q3X (K q4C (K qcE (K qg7 (K q1s (K qbl (K q3W (K q7r (K qpT (K q4x (K q6M (K qlK (K qiO (K qiu (K q02 (K qrz (K qrD (K q2I (K qrE (K q1j (K qio (K qin (K qim (K q2P (K q3a (K q6S (K qn0 (K q9A (K qm9 (K qmF (K qm6 (K qco (K qjV (K qfe (K qcC (K qq5 (K qfV (K qki (K q7u .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qiK := g4 2 11 7 3 8 10 (by decide)
abbrev qa6 := g1 5 6 10 11 14 (by decide)
abbrev qoM := g3 5 11 6 10 9 10 (by decide)
abbrev q7q := g1 1 2 5 9 10 (by decide)
abbrev qa9 := g1 5 6 10 13 14 (by decide)
abbrev q4y := (pk 6 9 10 12 (by decide)).2.1
abbrev q5B := (pk 10 12 13 14 (by decide)).2.2.2.2.1
abbrev qm7 := g3 3 12 6 10 4 11 (by decide)
abbrev qiz := g3 2 10 7 9 3 6 (by decide)
abbrev qrG := R [3414,1675,1133,591,2230] (K qqh (K qqx (K qqf (K qqv (K qqg (K qqd (K qry (K qqj (K qqi (K qqc (K qqe (K qne (K qaQ (K qd2 (K q5F (K qbt (K q76 (K qic (K q1k (K qlO (K q70 (K qiK (K qlj (K q02 (K q1s (K qbl (K q6O (K q30 (K q9D (K q3Y (K q9C (K q3X (K q4C (K q4E (K qa6 (K q4x (K qoM (K qcE (K q5q (K qpT (K q7q (K qg7 (K qfh (K qa9 (K qrF (K q4J (K q4y (K q5B (K q9U (K qm5 (K qm7 (K qin (K qiz (K qcj (K qpF .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qbo := g2 0 1 2 7 8 11 (by decide)
abbrev qbq := g2 0 1 2 7 8 13 (by decide)
abbrev qp7 := g3 6 11 7 8 9 10 (by decide)
abbrev q9P := g1 4 10 11 12 13 (by decide)
abbrev qbi := g1 10 11 12 13 14 (by decide)
abbrev qfi := g2 8 9 12 13 14 15 (by decide)
abbrev qk8 := g3 2 13 7 12 5 9 (by decide)
abbrev q4e := (pk 5 9 11 13 (by decide)).2.2.2.2.2.2.2
abbrev qlx := g3 3 11 6 9 4 10 (by decide)
abbrev qpc := g3 6 13 7 8 9 11 (by decide)
abbrev qrH := R [1265,4507,3415,2770,586,37,1685,1133,591,2939] (K qqe (K qqi (K qql (K qry (K qqb (K q02 (K qcj (K q0G (K qbo (K qbq (K qbs (K qpa (K qby (K qp7 (K q9P (K qbi (K q3S (K qfi (K qcG (K qpO (K q7q (K qa2 (K qgH (K qk8 (K qjz (K q4e (K qlx (K qpc .nil)))))))))))))))))))))))))))) (by decide +kernel)
abbrev q4M := (pk 7 8 11 12 (by decide)).1
abbrev qlz := g3 3 11 7 8 4 10 (by decide)
abbrev qrI := R [3864,1776,3415,1685,3961] (K qqb (K qqi (K q4M (K qpa (K qlz (K q9P .nil)))))) (by decide +kernel)
abbrev q9R := g1 4 10 11 14 15 (by decide)
abbrev q9x := g1 4 5 10 11 14 (by decide)
abbrev qq7 := g3 9 15 12 13 11 14 (by decide)
abbrev qpx := g4 6 15 7 8 12 13 (by decide)
abbrev qrJ := R [5018,4989,2390,6588,2228,2768,4507,3326] (K qqi (K qqe (K qbi (K qq5 (K q9R (K q9x (K qq7 (K qoQ (K qpx .nil))))))))) (by decide +kernel)
abbrev q5D := (pk 11 12 14 15 (by decide)).2.2.2.2.2.1
abbrev qq1 := g4 8 15 13 9 11 14 (by decide)
abbrev qpB := g4 6 15 7 9 12 14 (by decide)
abbrev q4Z := (pk 7 8 13 15 (by decide)).2.2.2.2.1
abbrev q9v := g1 4 5 9 12 14 (by decide)
abbrev qbw := g2 0 1 2 7 13 15 (by decide)
abbrev qrK := R [6111,5019,4989,1203,3385,3867,2226,37,591,3326] (K qqy (K qqk (K q5D (K qq1 (K qpB (K q4Z (K q9v (K qbw (K qkh .nil))))))))) (by decide +kernel)
abbrev q6N := g1 1 2 3 4 10 (by decide)
abbrev qdH := g2 2 4 5 6 7 13 (by decide)
abbrev qdG := g2 2 4 5 6 7 12 (by decide)
abbrev qaP := g1 6 7 11 12 13 (by decide)
abbrev q4V := (pk 7 8 12 13 (by decide)).2.2.1
abbrev qdP := g2 2 4 5 7 12 13 (by decide)
abbrev qbu := g2 0 1 2 7 12 13 (by decide)
abbrev qbg := g1 9 11 12 13 14 (by decide)
abbrev qoU := g4 5 12 7 9 10 11 (by decide)
abbrev q1m := (pk 2 3 7 12 (by decide)).2.2.2.2.1
abbrev qjh := g4 2 12 7 4 5 6 (by decide)
abbrev qmi := g4 3 12 7 4 10 11 (by decide)
abbrev qad := g1 5 6 12 13 14 (by decide)
abbrev qjr := g4 2 12 7 5 9 11 (by decide)
abbrev q4B := (pk 6 9 12 13 (by decide)).1
abbrev q9t := g1 4 5 9 11 14 (by decide)
abbrev qpC := g4 6 15 7 9 13 14 (by decide)
abbrev q9w := g1 4 5 9 13 14 (by decide)
abbrev qpp := g3 6 14 7 13 10 11 (by decide)
abbrev qjU := g3 2 13 6 8 5 9 (by decide)
abbrev qrL := R [4507,1675,1133,591,2230] (K qqg (K qqh (K qqv (K qqf (K qqc (K qqw (K qqi (K qqd (K qqe (K qqj (K qry (K qrG (K q76 (K qic (K qne (K qaQ (K qd2 (K q5F (K qbt (K q1k (K qlO (K q70 (K q6M (K qlK (K qiO (K qiu (K q02 (K q1s (K qbl (K q6O (K q6N (K qdJ (K qdH (K qdG (K qaP (K q9D (K qrH (K q1j (K qio (K qii (K qin (K q3a (K qrI (K q4V (K q4W (K qfe (K qdP (K qbu (K q9U (K qbg (K qbi (K qoU (K q1m (K qjh (K qm5 (K qpb (K q7q (K qmi (K qad (K qjr (K q4B (K q9t (K qpC (K q9w (K qrJ (K qrK (K q9R (K qpX (K qpp (K qpz (K qcC (K qco (K qjU (K qfV (K qki (K q7u .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qpW := g3 8 14 12 13 9 10 (by decide)
abbrev q9g := g1 3 6 9 10 14 (by decide)
abbrev qrM := R [6588,1746,4506,3320] (K qqi (K qqj (K qqe (K qbi (K qpW (K qpb (K q9g .nil))))))) (by decide +kernel)
abbrev qbv := g2 0 1 2 7 12 15 (by decide)
abbrev q0J := (pk 1 2 7 12 (by decide)).2.2.1
abbrev qpf := g3 6 13 7 12 8 11 (by decide)
abbrev qpQ := g4 7 15 12 8 13 14 (by decide)
abbrev qbC := g2 0 1 2 12 13 14 (by decide)
abbrev qlv := g3 3 11 6 8 4 10 (by decide)
abbrev q9Y := g1 5 6 8 13 14 (by decide)
abbrev qkz := g4 2 13 12 3 6 8 (by decide)
abbrev qrN := R [1273,4475,6589,3867,2768,2391,37,1685,1133,591,3320] (K qry (K qbu (K qbv (K q0J (K qpf (K qpQ (K qbC (K qlv (K q9Y (K qkz .nil)))))))))) (by decide +kernel)
abbrev qa0 := g1 5 6 9 10 14 (by decide)
abbrev qpU := g3 8 14 11 13 9 10 (by decide)
abbrev qk0 := g3 2 13 6 12 5 9 (by decide)
abbrev qjd := g4 2 12 7 3 6 8 (by decide)
abbrev qcD := g2 0 7 12 13 14 15 (by decide)
abbrev qjs := g4 2 12 7 6 8 11 (by decide)
abbrev qgE := g4 0 12 7 1 2 6 (by decide)
abbrev q7t := g1 1 2 6 8 9 (by decide)
abbrev qrO := R [3380,3482,6589,2875,3867,3353,2768,2391,4473,2770,586,37,1685,1133,591,3320] (K qqg (K qqj (K qry (K qqp (K q3S (K qa0 (K q7q (K qpU (K qk0 (K qrN (K qjd (K qk8 (K qlv (K qcD (K qjs (K qgE (K q7t .nil))))))))))))))))) (by decide +kernel)
abbrev q4D := (pk 6 10 11 13 (by decide)).1
abbrev qpD := g4 6 15 7 10 13 14 (by decide)
abbrev q9M := g1 4 9 10 13 14 (by decide)
abbrev qpS := g3 8 13 11 12 9 10 (by decide)
abbrev qaC := g1 6 7 8 12 13 (by decide)
abbrev qbp := g2 0 1 2 7 8 12 (by decide)
abbrev q9Q := g1 4 10 11 13 14 (by decide)
abbrev q9X := g1 5 6 8 12 13 (by decide)
abbrev q4S := (pk 7 8 11 13 (by decide)).1
abbrev q4A := (pk 6 9 11 13 (by decide)).1
abbrev qpE := g4 6 15 7 12 13 14 (by decide)
abbrev qpg := g3 6 13 7 12 9 10 (by decide)
abbrev qeG := g2 3 7 12 13 14 15 (by decide)
abbrev qoW := g3 5 13 6 12 9 10 (by decide)
abbrev qrP := R [1675,1133,591,2230] (K qqh (K qqv (K qqf (K qqi (K qqb (K qqe (K qqj (K qqg (K qqc (K qry (K qqd (K qqp (K q76 (K qic (K qdJ (K qdG (K q1s (K qne (K qaQ (K q30 (K q9D (K q3Y (K qd2 (K q6M (K q6N (K q5F (K qbl (K qbt (K qiO (K q1k (K qiu (K qlO (K qlK (K q70 (K qrG (K q4D (K qpD (K q9M (K qpS (K qrL (K qaC (K qpT (K qbp (K q9Q (K q1j (K qio (K qii (K qin (K qlz (K qlx (K q9X (K q4S (K q4A (K qpC (K q9w (K qrM (K qpE (K qrO (K qpg (K qeG (K qbu (K qcD (K qmf (K qjd (K qoW (K qlv (K q7q (K qjs (K qk0 (K q7t (K qgE .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qoP := g4 5 11 6 8 9 10 (by decide)
abbrev q8z := g1 3 4 5 8 9 (by decide)
abbrev q37 := (pk 4 5 8 11 (by decide)).2.2.1
abbrev qah := g1 5 8 11 13 14 (by decide)
abbrev q49 := (pk 5 8 11 12 (by decide)).2.2.2.2.2.1
abbrev qll := g3 3 11 4 5 9 10 (by decide)
abbrev qoL := g3 5 11 6 8 9 10 (by decide)
abbrev q4t := (pk 6 8 11 12 (by decide)).1
abbrev qpw := g4 6 15 7 8 11 12 (by decide)
abbrev qqa := g3 10 15 11 12 13 14 (by decide)
abbrev qfd := g2 6 8 12 13 14 15 (by decide)
abbrev q9m := g1 3 9 10 13 14 (by decide)
abbrev qji := g4 2 12 7 4 5 8 (by decide)
abbrev qoZ := g3 5 13 8 12 9 10 (by decide)
abbrev qrQ := R [1264,1674,2230] (K qqh (K qqv (K qqj (K qqg (K qqc (K qqd (K qqe (K qqi (K qry (K q30 (K qoP (K q8z (K q37 (K qah (K q9C (K q49 (K qll (K q76 (K qdJ (K qdG (K q1s (K q3X (K q6k (K qiq (K qio (K qii (K q8A (K q3S (K qoL (K qpb (K q4t (K qpf (K qpw (K qbi (K qqa (K qcn (K qfd (K q9m (K qji (K qoZ .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qcO := g2 1 2 8 9 10 11 (by decide)
abbrev qcI := g2 1 2 7 8 11 12 (by decide)
abbrev q3c := (pk 4 5 9 11 (by decide)).1
abbrev q9O := g1 4 9 11 13 14 (by decide)
abbrev q2Z := (pk 4 5 6 11 (by decide)).1
abbrev q79 := g1 1 2 4 6 11 (by decide)
abbrev qcK := g2 1 2 7 8 12 15 (by decide)
abbrev qhN := g4 1 12 2 2 7 8 (by decide)
abbrev qhZ := g4 1 12 7 2 7 8 (by decide)
abbrev q9q := g1 3 10 11 13 14 (by decide)
abbrev q5I := g1 0 1 2 3 10 (by decide)
abbrev qq0 := g4 8 15 12 9 13 14 (by decide)
abbrev qcR := g2 1 2 12 13 14 15 (by decide)
abbrev qcZ := g2 1 7 12 13 14 15 (by decide)
abbrev qph := g3 6 13 7 12 9 11 (by decide)
abbrev qkG := g4 2 13 12 4 6 9 (by decide)
abbrev q8F := g1 3 4 6 9 11 (by decide)
abbrev qiE := g3 2 11 6 9 3 10 (by decide)
abbrev qgj := g4 0 12 1 1 7 8 (by decide)
abbrev qia := g4 1 13 12 2 6 9 (by decide)
abbrev qbR := g2 0 1 12 13 14 15 (by decide)
abbrev qrR := R [4506,1674,591,2230] (K qqv (K qqi (K qqd (K qqh (K qqb (K qqe (K qqj (K qqg (K qqf (K qqm (K qqu (K qry (K q76 (K qrQ (K q0G (K qcO (K qiu (K q9C (K q30 (K qoP (K q8z (K q37 (K q49 (K qcI (K qp7 (K q3S (K q8A (K q3c (K q9O (K qa0 (K q0H (K q6n (K qdG (K q2Z (K q79 (K qaC (K qpT (K qpW (K qbp (K qcK (K qhN (K qhZ (K q9q (K q5I (K qq0 (K qcR (K qcZ (K qa4 (K qph (K qkG (K q8F (K qiE (K qfE (K qfl (K qgj (K qia (K qbR .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q5N := g1 0 1 2 4 10 (by decide)
abbrev q5O := g1 0 1 2 4 11 (by decide)
abbrev qk7 := g3 2 13 7 12 4 11 (by decide)
abbrev qi0 := g4 1 12 8 2 6 9 (by decide)
abbrev qcN := g2 1 2 7 12 14 15 (by decide)
abbrev qiv := g3 2 10 6 9 3 4 (by decide)
abbrev qiw := g3 2 10 6 9 4 5 (by decide)
abbrev qiG := g3 2 11 6 9 4 10 (by decide)
abbrev qjW := g3 2 13 6 9 4 11 (by decide)
abbrev qpo := g3 6 14 7 12 9 13 (by decide)
abbrev q8T := g1 3 4 10 11 14 (by decide)
abbrev qp5 := g3 5 14 9 13 10 11 (by decide)
abbrev qrS := R [36,3994,1677,2874,3385,792,6623,3382,3380,2427,105,1674,591,1163] (K qqv (K qqd (K qqf (K qqh (K q6J (K qdG (K q5N (K q5O (K qfl (K qk7 (K qi0 (K qcN (K qiv (K qiw (K qiG (K qjW (K qpo (K q8B (K q8T (K qp5 .nil)))))))))))))))))))) (by decide +kernel)
abbrev qpu := g3 6 15 7 8 13 14 (by decide)
abbrev qk3 := g3 2 13 7 12 4 5 (by decide)
abbrev q42 := (pk 5 6 13 14 (by decide)).2.2.2.2.2.1
abbrev q8C := g1 3 4 5 13 14 (by decide)
abbrev qrT := R [3994,1677,2874,2778,3385,792,280,6623,3382,3380,1265,2427,105,1674,591,1163] (K qry (K qqb (K qrS (K qbs (K qgH (K qpu (K qk3 (K q42 (K q8C .nil))))))))) (by decide +kernel)
abbrev qcJ := g2 1 2 7 8 12 13 (by decide)
abbrev q5E := (pk 12 13 14 15 (by decide)).2.2.2.2.1
abbrev q5f := (pk 8 12 13 14 (by decide)).2.2.2.2.1
abbrev qd1 := g2 1 8 12 13 14 15 (by decide)
abbrev qcQ := g2 1 2 8 13 14 15 (by decide)
abbrev qi3 := g4 1 12 8 4 6 9 (by decide)
abbrev qkm := g4 2 13 8 4 5 6 (by decide)
abbrev qkn := g4 2 13 8 4 5 9 (by decide)
abbrev qdO := g2 2 4 5 7 8 15 (by decide)
abbrev q9p := g1 3 10 11 12 13 (by decide)
abbrev qoT := g3 5 12 7 8 10 11 (by decide)
abbrev qrU := R [6589,3382,4507,3380,1265,2427,105,1674,653,591,1163] (K qqj (K qqe (K qql (K qqd (K qry (K qqw (K qqf (K qqi (K qcJ (K q0G (K qcO (K qiu (K q3S (K q8A (K q5E (K qfi (K q5f (K qcG (K qd1 (K qa2 (K qcQ (K qi3 (K qkm (K qkn (K q8E (K qrT (K qpO (K qdO (K qbs (K q5I (K qfl (K qi0 (K qiE (K qiw (K q9p (K q8B (K qoT .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q0P := (pk 1 4 5 6 (by decide)).2.2.1
abbrev q2i := (pk 3 4 5 11 (by decide)).2.2.2.1
abbrev q8W := g1 3 4 11 12 13 (by decide)
abbrev q8X := g1 3 4 11 13 14 (by decide)
abbrev q9Z := g1 5 6 9 10 13 (by decide)
abbrev q3J := (pk 4 9 11 12 (by decide)).2.2.2.2.2.1
abbrev qp9 := g3 6 12 7 8 9 11 (by decide)
abbrev q9r := g1 3 11 12 13 14 (by decide)
abbrev qko := g4 2 13 8 4 6 10 (by decide)
abbrev q2a := (pk 2 8 12 13 (by decide)).2.2.1
abbrev qar := g1 5 10 12 13 14 (by decide)
abbrev qpe := g3 6 13 7 8 10 12 (by decide)
abbrev qiT := g3 2 12 6 10 3 11 (by decide)
abbrev qi8 := g4 1 13 8 2 6 10 (by decide)
abbrev qrV := R [651,591,2230] (K qqh (K qqg (K qqd (K qqi (K qqe (K qqj (K qqf (K qqu (K qqb (K qry (K q30 (K qoP (K q2Z (K q79 (K q76 (K q9C (K q0P (K qgS (K qrP (K q8z (K q2i (K q6n (K q37 (K q8W (K q8X (K q49 (K qrQ (K q0G (K q0H (K qcI (K qcO (K qp7 (K qiu (K q3R (K q3S (K q9Z (K q8A (K qfh (K q3c (K qa9 (K q3J (K qrR (K qcJ (K qp9 (K qrU (K q9r (K qbi (K qcE (K qpa (K qpF (K qa6 (K q3W (K qpX (K q8B (K qcL (K qcQ (K qiA (K qko (K q2a (K qg7 (K q8G (K qjG (K q5J (K qfl (K qfE (K qar (K q0b (K qpe (K qbQ (K qiT (K qi8 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qaR := g1 6 7 12 13 14 (by decide)
abbrev qoV := g4 5 12 8 9 10 11 (by decide)
abbrev q7Y := g1 1 4 5 9 10 (by decide)
abbrev qjj := g4 2 12 7 4 5 9 (by decide)
abbrev qan := g1 5 9 12 13 14 (by decide)
abbrev qoR := g3 5 12 6 9 10 11 (by decide)
abbrev qrW := R [6588,2840,2770,37,650,591,1163] (K qqv (K qqd (K qqi (K qqj (K qqc (K qqb (K qqe (K qdG (K qbi (K qaR (K qcE (K qoV (K qbu (K qg7 (K q7Y (K qjj (K qio (K qan (K qbp (K qbq (K qpd (K qpF (K qoR (K qiA (K q7Z .nil))))))))))))))))))))))))) (by decide +kernel)
abbrev qdQ := g2 2 4 5 8 12 13 (by decide)
abbrev qeu := g2 2 8 12 13 14 15 (by decide)
abbrev qjF := g4 2 12 8 4 5 6 (by decide)
abbrev q40 := (pk 5 6 12 13 (by decide)).2.2.2.2.2.1
abbrev q81 := g1 1 4 5 12 13 (by decide)
abbrev qiU := g3 2 12 7 8 4 5 (by decide)
abbrev qdS := g2 2 4 5 12 14 15 (by decide)
abbrev q41 := (pk 5 6 12 14 (by decide)).2.1
abbrev q43 := (pk 5 6 13 14 (by decide)).2.2.2.2.2.2.2
abbrev q82 := g1 1 4 5 13 14 (by decide)
abbrev qrX := R [4507,2770,37,2225,650,591,1163] (K qqv (K qqd (K qqb (K qry (K qdJ (K qdQ (K qrW (K q5E (K qpE (K qfe (K qcG (K qeu (K qgH (K qjF (K q40 (K q81 (K qiU (K qdS (K qbs (K q41 (K qpu (K qpO (K q43 (K qk3 (K q82 .nil))))))))))))))))))))))))) (by decide +kernel)
abbrev q0v := (pk 1 2 3 7 (by decide)).2.1
abbrev q7X := g1 1 4 5 8 9 (by decide)
abbrev qhx := g3 1 11 4 5 2 7 (by decide)
abbrev qhy := g3 1 11 4 5 3 7 (by decide)
abbrev q00 := (pk 0 1 2 4 (by decide)).2.2.2.1
abbrev q6T := g1 1 2 3 6 9 (by decide)
abbrev qlN := g4 3 11 7 6 9 10 (by decide)
abbrev qrY := R [591,2230] (K qqh (K qqj (K qqd (K qqb (K qqc (K qqf (K qqe (K q30 (K qoP (K q76 (K q0v (K qrV (K q7X (K q63 (K qhx (K qhy (K q00 (K qiO (K qiu (K qrX (K qaC (K qrR (K qbp (K qrP (K qio (K q6T (K q7Y (K qlN (K q3S .nil))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qeq := g2 2 7 12 13 14 15 (by decide)
abbrev qrZ := R [3381,4955,1273,3320] (K qqe (K qqi (K qry (K qpb (K qpg (K qbi (K qeq .nil))))))) (by decide +kernel)
abbrev q1h := (pk 2 3 7 8 (by decide)).1
abbrev q1X := (pk 2 7 8 12 (by decide)).2.2.2.2.1
abbrev q1o := (pk 2 3 8 12 (by decide)).1
abbrev q1W := (pk 2 7 8 12 (by decide)).2.2.1
abbrev qhz := g3 1 11 4 5 9 10 (by decide)
abbrev q5A := (pk 10 11 13 14 (by decide)).2.2.2.2.2.1
abbrev q8r := g1 1 9 10 13 14 (by decide)
abbrev qdE := g2 2 3 12 13 14 15 (by decide)
abbrev qb3 := g1 6 10 11 13 14 (by decide)
abbrev q16 := (pk 2 3 4 6 (by decide)).2.2.2.2.2.2.2
abbrev q6U := g1 1 2 3 6 10 (by decide)
abbrev qlk := g3 3 11 4 5 6 10 (by decide)
abbrev qbV := g2 0 2 3 7 8 12 (by decide)
abbrev qdt := g2 2 3 7 8 12 15 (by decide)
abbrev q84 := g1 1 4 6 9 10 (by decide)
abbrev qmU := g4 3 13 12 4 6 9 (by decide)
abbrev qs0 := R [1132,2770,4506,2230] (K qqg (K qqe (K qqj (K qqb (K qqh (K qqv (K qqd (K qqf (K qqc (K qry (K qqm (K q76 (K qic (K qrY (K q7w (K q1h (K qaC (K q1X (K q1o (K qdG (K q1W (K qh3 (K qhz (K qpT (K q5A (K q8r (K qrZ (K qa0 (K qpW (K qdE (K q3S (K q7Y (K qb3 (K q63 (K q2Z (K q79 (K q16 (K q6U (K qlk (K ql9 (K qbV (K qdt (K qfm (K qq0 (K q84 (K qa4 (K qmU .nil))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q2f := (pk 3 4 5 6 (by decide)).2.2.1
abbrev qkA := g4 2 13 12 3 6 9 (by decide)
abbrev qcs := g2 0 2 12 13 14 15 (by decide)
abbrev q0l := (pk 0 2 7 12 (by decide)).2.2.1
abbrev qs1 := R [1675,2770,4506,2230] (K qqj (K qqe (K qqb (K qqh (K qqg (K qqv (K qqd (K qqc (K qqf (K qqm (K qry (K qqu (K qs0 (K qrY (K qh3 (K q76 (K qdG (K q7w (K qaC (K q1W (K qhz (K qpT (K q5A (K q8r (K qrZ (K q3S (K q7Y (K q3c (K q9O (K qa0 (K qpW (K qeq (K qph (K qic (K q1h (K q1X (K q1o (K qdE (K q9Q (K q63 (K q2f (K qd2 (K ql9 (K q6N (K qdt (K qlx (K qq0 (K qa4 (K qkA (K qmU (K qcs (K q84 (K q0l (K qfI .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qgn := g4 0 12 2 1 3 4 (by decide)
abbrev qmy := g3 3 13 4 12 6 9 (by decide)
abbrev qs2 := R [3387,2259,39,617,2458,6589,3380,1273,1165] (K qry (K qqt (K qkG (K qcs (K q0l (K qgn (K qfH (K qmy (K q7Q .nil))))))))) (by decide +kernel)
abbrev qng := g4 4 11 5 8 9 10 (by decide)
abbrev q1G := (pk 2 4 8 12 (by decide)).1
abbrev q33 := (pk 4 5 7 11 (by decide)).1
abbrev q7d := g1 1 2 4 7 11 (by decide)
abbrev qek := g2 2 4 12 13 14 15 (by decide)
abbrev qe0 := g2 2 4 7 8 12 15 (by decide)
abbrev qck := g2 0 2 7 8 12 15 (by decide)
abbrev qfF := g4 0 7 2 1 3 4 (by decide)
abbrev qs3 := R [2770,4506,2230] (K qqw (K qqg (K qqe (K qqb (K qqh (K qqd (K qqj (K qqv (K qqu (K qry (K qqm (K qqc (K q76 (K qdG (K qrY (K q7w (K qaC (K q1W (K qh3 (K qhz (K qpT (K q5A (K q8r (K qrZ (K qng (K q7e (K q1X (K q1G (K q33 (K q7d (K q2Z (K q79 (K qa0 (K q8Z (K qpW (K qh2 (K qek (K qs1 (K q2j (K q7A (K q5V (K qh1 (K q8E (K qs2 (K qa4 (K qq0 (K qe0 (K qck (K q8J (K qfF .nil)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q80 := g1 1 4 5 11 14 (by decide)
abbrev q3Z := (pk 5 6 11 14 (by decide)).2.2.2.2.2.1
abbrev qdy := g2 2 3 8 9 10 11 (by decide)
abbrev q58 := (pk 8 9 12 13 (by decide)).2.2.2.2.1
abbrev qdN := g2 2 4 5 7 8 12 (by decide)
abbrev q5z := (pk 10 11 13 14 (by decide)).2.2.2.1
abbrev q4G := (pk 6 10 11 14 (by decide)).2.2.2.2.2.2.2
abbrev q4z := (pk 6 9 10 14 (by decide)).2.2.2.2.2.1
abbrev qnf := g4 4 11 5 5 6 9 (by decide)
abbrev qdL := g2 2 4 5 6 9 12 (by decide)
abbrev qb1 := g1 6 9 11 13 14 (by decide)
abbrev qcp := g2 0 2 8 9 10 11 (by decide)
abbrev qkV := g4 2 13 12 8 9 11 (by decide)
abbrev q9h := g1 3 6 9 12 13 (by decide)
abbrev qgp := g4 0 12 2 1 4 8 (by decide)
abbrev qgv := g4 0 12 2 3 4 8 (by decide)
abbrev qhj := g3 1 9 4 8 3 6 (by decide)
abbrev ql8 := g3 3 9 4 8 5 6 (by decide)
abbrev q5X := g1 0 1 3 6 10 (by decide)
abbrev qfG := g4 0 7 2 1 3 5 (by decide)
abbrev qs4 := R [4506,2230] (K qqh (K qqv (K qqb (K qql (K qqw (K qqc (K qqd (K qqg (K qqe (K qqj (K qqk (K qry (K q30 (K qrY (K qh3 (K q80 (K q3Z (K q76 (K qic (K q7w (K q1h (K qdy (K qhz (K q63 (K qdG (K qng (K qaC (K q58 (K qpT (K qdN (K q1W (K q5z (K q5A (K qb3 (K q95 (K q4G (K q8r (K qrZ (K qs3 (K q4z (K qn1 (K qnf (K qiu (K qlc (K qdL (K qpW (K q3v (K qb1 (K qcp (K qkV (K q6n (K qlk (K q9h (K q0k (K qcs (K qgp (K qgv (K qhj (K ql8 (K q5X (K q7K (K qfG .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q26 := (pk 2 8 9 12 (by decide)).2.2.1
abbrev qer := g2 2 8 9 10 11 12 (by decide)
abbrev qs5 := R [1299,4507] (K qql (K qqe (K qqj (K qry (K qqi (K q26 (K qer (K qeu (K qbi .nil))))))))) (by decide +kernel)
abbrev qef := g2 2 4 8 13 14 15 (by decide)
abbrev qcr := g2 0 2 8 13 14 15 (by decide)
abbrev qmO := g4 3 13 8 4 6 10 (by decide)
abbrev q7D := g1 1 3 4 6 11 (by decide)
abbrev qms := g3 3 13 4 8 6 10 (by decide)
abbrev qs6 := R [3414,1307,3380,2230] (K qqc (K qqv (K qqh (K qqe (K qqj (K qry (K qqu (K qqd (K qqt (K q76 (K qs4 (K qs5 (K qiu (K q3R (K q9Z (K qfh (K qa9 (K qrY (K q8Z (K qh2 (K qh3 (K q63 (K qic (K q7w (K q1h (K qng (K q7e (K q2Z (K qa6 (K qpX (K qdC (K qef (K qcr (K q0k (K qfI (K q85 (K qmO (K q2f (K q7D (K q2j (K q5V (K qfS (K qfH (K qms (K q7R .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qds := g2 2 3 7 8 12 13 (by decide)
abbrev qdZ := g2 2 4 7 8 12 13 (by decide)
abbrev qs7 := R [3865,5497,2230] (K qqw (K qqj (K qqe (K qqd (K qqh (K qqv (K qqc (K qrY (K q76 (K qs4 (K qs5 (K qiu (K qdG (K qpb (K q8Z (K qh2 (K qh3 (K q30 (K qoP (K q7X (K qdQ (K qoV (K q7Y (K q7w (K qic (K q33 (K q7d (K qds (K qdZ (K qcj (K ql9 (K q8J (K q2j (K q7A (K qfF (K q5V .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q0R := (pk 1 4 5 11 (by decide)).2.2.2.1
abbrev q88 := g1 1 4 11 12 13 (by decide)
abbrev q1Z := (pk 2 7 8 13 (by decide)).2.2.2.2.1
abbrev qkk := g4 2 13 8 3 6 10 (by decide)
abbrev qs8 := R [6588,2230] (K qqc (K qqh (K qqi (K qry (K qqj (K qqe (K qqu (K qqb (K qqv (K qqd (K qqf (K q76 (K qs4 (K qs5 (K qiu (K qrY (K qh3 (K q0R (K q88 (K q63 (K q7w (K qic (K qdG (K q2Z (K q79 (K q30 (K qbi (K qcE (K qpb (K q3R (K q9Z (K qfh (K qa9 (K qs7 (K qpa (K qpF (K q3W (K qs6 (K q7Z (K q1Z (K qko (K q2a (K qjG (K q85 (K q8G (K qar (K qh1 (K qpe (K q7A (K qd2 (K qli (K q6O (K qgd (K qm7 (K qfm (K qkk .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q0E := (pk 1 2 6 7 (by decide)).1
abbrev q5b := (pk 8 10 11 12 (by decide)).1
abbrev qfj := g2 8 10 12 13 14 15 (by decide)
abbrev q8q := g1 1 9 10 12 13 (by decide)
abbrev qep := g2 2 7 8 13 14 15 (by decide)
abbrev q27 := (pk 2 8 10 12 (by decide)).2.2.1
abbrev qjI := g4 2 12 8 4 6 9 (by decide)
abbrev qp8 := g3 6 12 7 8 9 10 (by decide)
abbrev qiD := g4 2 10 8 4 5 6 (by decide)
abbrev qgK := g4 0 12 8 1 4 6 (by decide)
abbrev qgQ := g4 0 12 8 2 7 9 (by decide)
abbrev qnZ := g3 4 13 6 12 5 9 (by decide)
abbrev qkt := g4 2 13 8 6 9 11 (by decide)
abbrev qpI := g4 7 13 8 9 10 11 (by decide)
abbrev q4g := (pk 5 10 11 13 (by decide)).2.2.2.2.2.2.2
abbrev q2z := (pk 3 5 6 10 (by decide)).2.2.2.2.2.2.2
abbrev qbW := g2 0 2 3 7 8 15 (by decide)
abbrev qgN := g4 0 12 8 2 3 7 (by decide)
abbrev qmK := g3 3 13 7 12 5 10 (by decide)
abbrev qs9 := R [2230] (K qqg (K qqh (K qqj (K qqr (K qqx (K qql (K qqo (K qqb (K qqu (K qqv (K qqd (K qqc (K qqe (K qqi (K qqf (K qry (K q9C (K q9D (K q2Z (K q30 (K q76 (K q79 (K qoP (K qdJ (K qic (K qrY (K q7w (K q0E (K qh3 (K q7X (K q63 (K qhz (K q37 (K q49 (K q5b (K qs4 (K qs5 (K qiu (K qs8 (K qfi (K qpE (K qfj (K qfe (K q5f (K qcG (K qeu (K qaJ (K qa2 (K q8q (K qep (K q27 (K qjI (K qp8 (K qiD (K q84 (K q8E (K q3S (K q7u (K qfI (K qgK (K qh1 (K q7Y (K q0k (K qgQ (K qnZ (K q7A (K qcr (K q7x (K q4e (K qd2 (K ql9 (K qkt (K qpF (K qpI (K q6N (K q9P (K q4g (K qlx (K qjz (K q6U (K qfm (K q2z (K qbW (K qgN (K qpO (K qmK .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qew := g2 3 4 5 6 7 15 (by decide)
abbrev qbJ := g2 0 1 4 5 6 7 (by decide)
abbrev q05 := (pk 0 1 3 4 (by decide)).2.1
abbrev qmE := g3 3 13 6 12 4 5 (by decide)
abbrev qgJ := g4 0 12 8 1 3 6 (by decide)
abbrev qsa := R [41,653,1135,2907,3385,3004,1777,1675,2772,3380,1304,280,6589] (K qqv (K qqd (K qqf (K qry (K qew (K qpE (K qct (K qbJ (K q05 (K q82 (K qmE (K qgJ (K q7Q (K qjz (K q6U (K qfm (K q2z (K qbW (K qgN (K qpO (K qmK .nil))))))))))))))))))))) (by decide +kernel)
abbrev q3T := (pk 5 6 9 10 (by decide)).2.2.2.2.2.2.2
abbrev qlP := g4 3 11 8 4 5 6 (by decide)
abbrev qmN := g4 3 13 8 4 5 11 (by decide)
abbrev qly := g3 3 11 7 8 4 5 (by decide)
abbrev qlQ := g4 3 11 8 4 5 10 (by decide)
abbrev qab := g1 5 6 11 13 14 (by decide)
abbrev q4k := (pk 5 11 13 14 (by decide)).2.2.2.2.2.1
abbrev q8w := g1 2 5 6 9 10 (by decide)
abbrev qjB := g4 2 12 8 3 7 9 (by decide)
abbrev qlD := g3 3 11 7 9 4 5 (by decide)
abbrev q51 := (pk 7 9 11 13 (by decide)).1
abbrev q62 := g1 0 1 4 5 10 (by decide)
abbrev qlw := g3 3 11 6 9 4 5 (by decide)
abbrev qka := g3 2 13 7 12 6 11 (by decide)
abbrev qal := g1 5 9 11 12 13 (by decide)
abbrev qiJ := g4 2 11 6 4 5 9 (by decide)
abbrev qsb := R [1675,3963,2772,1818,1814,1137,1810,3862,1304,280,3864,5564,6589,2903] (K qql (K qqo (K qqe (K qqg (K qqh (K qqf (K qqd (K qqv (K qs9 (K qry (K qqb (K qqi (K qa9 (K qp7 (K q3T (K qfi (K qaJ (K q2f (K qd2 (K qlP (K qmN (K qlc (K qly (K qlQ (K qmO (K q5F (K qab (K q4k (K q8w (K qa2 (K q8a (K q1j (K q75 (K q9A (K q78 (K qbl (K qjI (K qgW (K q7q (K q84 (K qjB (K qlD (K q51 (K qsa (K q62 (K qgS (K qh3 (K qjz (K qgH (K qbs (K qlw (K qpO (K qpN (K qp9 (K qk8 (K qka (K qal (K q9w (K qiJ .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q0z := (pk 1 2 4 5 (by decide)).2.2.2.2.2.1
abbrev qhG := g4 1 11 8 4 5 10 (by decide)
abbrev qhF := g4 1 11 8 4 5 9 (by decide)
abbrev qiH := g3 2 11 7 8 4 5 (by decide)
abbrev q6m := g1 0 3 4 5 10 (by decide)
abbrev qiF := g3 2 11 6 9 4 5 (by decide)
abbrev qsc := R [651,2235,1677,3385,2227,1674,790,3862,792,280,3864,6589,2903] (K qqh (K qqd (K qqv (K qqi (K qqb (K qs9 (K qry (K q0z (K qh3 (K qhG (K qhF (K qiH (K q6m (K qal (K qp9 (K qiF (K qi0 (K qfl (K qgH (K qbs (K qk3 (K qpO .nil)))))))))))))))))))))) (by decide +kernel)
abbrev qd6 := g2 2 3 4 6 7 15 (by decide)
abbrev qju := g4 2 12 8 3 4 6 (by decide)
abbrev qo1 := g3 4 13 6 12 5 11 (by decide)
abbrev qna := g3 4 11 7 8 5 10 (by decide)
abbrev qnc := g3 4 11 7 9 5 10 (by decide)
abbrev qn8 := g3 4 11 6 9 5 10 (by decide)
abbrev qiR := g4 2 11 8 4 5 10 (by decide)
abbrev q9N := g1 4 9 11 12 13 (by decide)
abbrev qiP := g4 2 11 8 3 4 9 (by decide)
abbrev q8S := g1 3 4 9 13 14 (by decide)
abbrev qk5 := g3 2 13 7 12 4 9 (by decide)
abbrev qsd := R [3385,2356,2290,1165,40,2227,1674,3963,1302,790,3862,1304,792,280,3864,6589,2903] (K qqe (K qqf (K qqt (K qs9 (K qqg (K qqb (K qqh (K qry (K qqi (K qqu (K q7g (K q6J (K qp7 (K qjI (K q8E (K q2k (K qd6 (K qju (K qpE (K qo1 (K q4k (K q8C (K qsc (K q62 (K qna (K qnc (K qn8 (K qiR (K qda (K q51 (K qp9 (K q5K (K qpO (K qpN (K q9N (K qiP (K q7H (K q8S (K qh1 (K qk5 (K qgH .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q0B := (pk 1 2 4 6 (by decide)).2.2.2.2.2.1
abbrev q0Q := (pk 1 4 5 6 (by decide)).2.2.2.2.2.2.1
abbrev q0T := (pk 1 4 6 7 (by decide)).1
abbrev qi4 := g4 1 12 8 4 6 10 (by decide)
abbrev q1t := (pk 2 4 5 6 (by decide)).2.2.2.2.2.2.1
abbrev qi5 := g4 1 12 8 4 7 9 (by decide)
abbrev q3o := (pk 4 6 9 10 (by decide)).2.2.2.2.2.2.2
abbrev q9H := g1 4 6 9 12 13 (by decide)
abbrev qnn := g4 4 11 8 5 6 9 (by decide)
abbrev qku := g4 2 13 8 7 9 11 (by decide)
abbrev qha := g3 1 9 2 7 5 6 (by decide)
abbrev q8I := g1 3 4 6 13 14 (by decide)
abbrev qk4 := g3 2 13 7 12 4 6 (by decide)
abbrev qse := R [653,40,2227,1674,3417,3963,2326,1302,790,3862,1304,792,280,4541,3864,6589,2903,1298] (K qql (K qqo (K qqe (K qqf (K qqr (K qqc (K qqd (K qqg (K qqh (K qqb (K qry (K q6J (K qp7 (K qfi (K qaJ (K q0B (K q0Q (K q0T (K qi4 (K q1t (K qi5 (K q3o (K qsd (K qa2 (K q9H (K qiq (K qnn (K qiu (K qhg (K qir (K qb1 (K q75 (K q5K (K qcQ (K qnc (K qku (K qha (K qgH (K qbs (K qpu (K qpO (K q8I (K qk4 .nil))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qh8 := g3 1 9 2 4 5 6 (by decide)
abbrev qb0 := g1 6 9 11 12 13 (by decide)
abbrev qjO := g4 2 12 8 4 9 11 (by decide)
abbrev qjR := g4 2 12 8 7 9 11 (by decide)
abbrev qlr := g3 3 11 4 9 5 10 (by decide)
abbrev q6R := g1 1 2 3 5 10 (by decide)
abbrev q1E := (pk 2 4 7 12 (by decide)).2.2.2.2.1
abbrev q94 := g1 3 5 6 13 14 (by decide)
abbrev qo5 := g3 4 13 7 12 5 6 (by decide)
abbrev qsf := R [2771,3895,1682,1265,37,685,2326,1304,280,6589,2903,1298] (K qqv (K qqh (K qqi (K qqf (K qqb (K qry (K qqd (K qgZ (K qnn (K qh8 (K qb0 (K qjO (K qjR (K qlr (K qha (K q6R (K qgH (K qbs (K qit (K q1E (K qpu (K qpO (K q94 (K qo5 .nil)))))))))))))))))))))))) (by decide +kernel)
abbrev q7E := g1 1 3 4 7 9 (by decide)
abbrev qln := g3 3 11 4 7 5 10 (by decide)
abbrev q06 := (pk 0 1 3 4 (by decide)).2.2.1
abbrev q5U := g1 0 1 3 5 10 (by decide)
abbrev qsg := R [1678,618,2290,2294,40,2903] (K q7E (K qln (K q06 (K q5U .nil)))) (by decide +kernel)
abbrev qno := g4 4 11 8 5 6 10 (by decide)
abbrev q64 := g1 0 1 4 6 10 (by decide)
abbrev qiS := g4 2 11 8 4 6 10 (by decide)
abbrev qnb := g3 4 11 7 8 6 10 (by decide)
abbrev qoe := g3 4 13 9 12 6 10 (by decide)
abbrev q66 := g1 0 1 5 6 10 (by decide)
abbrev q5L := g1 0 1 2 4 6 (by decide)
abbrev qjM := g4 2 12 8 4 7 11 (by decide)
abbrev qnd := g3 4 11 7 9 6 10 (by decide)
abbrev qjv := g4 2 12 8 3 4 7 (by decide)
abbrev qo9 := g3 4 13 7 12 6 10 (by decide)
abbrev qsh := R [40,1674,3419,3417,3963,3961,2326,1169,1302,790,3862,1304,792,280,4541,3864,6589,3415,2903,1298] (K qql (K qqo (K qqf (K qqb (K qqe (K qqd (K qqv (K qqh (K qry (K qno (K qp7 (K q3T (K q8A (K q6J (K qfi (K qaJ (K qse (K q0P (K q64 (K q0a (K qiS (K qnb (K qoe (K q66 (K q5L (K q1B (K qjw (K qgZ (K qjM (K qjK (K qnd (K qsf (K q8Z (K qgT (K qsg (K qjv (K qda (K qo9 (K qpO .nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q56 := (pk 7 12 13 14 (by decide)).2.2.2.2.1
abbrev qe9 := g2 2 4 7 13 14 15 (by decide)
abbrev qc5 := g2 0 2 4 7 8 15 (by decide)
abbrev qmq := g3 3 13 4 7 6 10 (by decide)
abbrev ql7 := g3 3 9 4 7 5 6 (by decide)
abbrev qsi := R [3995,1709,2294,2290,2289,1164,1129,3419,3380,1304,6589,2903] (K qql (K qqh (K qry (K qqf (K qgT (K q7b (K qfi (K q56 (K qpO (K qe9 (K qc5 (K qda (K qmq (K qln (K ql7 (K q6U (K q5U (K qa2 (K qjz (K qfo (K q7Q .nil))))))))))))))))))))) (by decide +kernel)
abbrev qgO := g4 0 12 8 2 4 7 (by decide)
abbrev qlo := g3 3 11 4 7 6 10 (by decide)
abbrev qsj := R [1709,2294,2290,2289,1164,1129,3419,3380,1304,280,6589,3415,2903] (K qql (K qry (K qqh (K qqf (K q7b (K q78 (K qfi (K qgT (K qsi (K qo9 (K qjv (K qgO (K qln (K qlo (K ql7 (K q5U (K q6U (K qa2 (K qfo (K qjz (K q7Q .nil))))))))))))))))))))) (by decide +kernel)
abbrev qgL := g4 0 12 8 1 4 7 (by decide)
abbrev qhh := g3 1 9 4 7 3 6 (by decide)
abbrev qsk := R [2297,1747,619,1748,2290,1162,41,280] (K qqh (K q7b (K qgL (K qgO (K qhh (K qfk (K q5X .nil))))))) (by decide +kernel)
abbrev q0x := (pk 1 2 4 5 (by decide)).2.1
abbrev q7k := g1 1 2 5 6 10 (by decide)
abbrev q2y := (pk 3 5 6 10 (by decide)).2.2.2.2.2.1
abbrev q7J := g1 1 3 5 6 10 (by decide)
abbrev qjP := g4 2 12 8 5 6 9 (by decide)
abbrev qbL := g2 0 1 4 7 8 15 (by decide)
abbrev qsl := R [2290,2289,1164,41,1129,3419,3961,2772,3380,1304,280,6589,3415,2903] (K qql (K qqv (K qqd (K qqh (K qry (K q1r (K q78 (K qbJ (K q0x (K q7k (K qfi (K q7b (K qjM (K qsj (K q8Z (K q2y (K q7J (K qjP (K q9h (K qsk (K qo9 (K qpO (K qbL (K qc5 (K qhh (K qfk (K q5X .nil))))))))))))))))))))))))))) (by decide +kernel)
abbrev qnr := g4 4 11 8 7 9 10 (by decide)
abbrev q96 := g1 3 5 7 9 10 (by decide)
abbrev q0D := (pk 1 2 4 7 (by decide)).2.2.2.1
abbrev q0c := (pk 0 2 3 7 (by decide)).2.2.1
abbrev q6c := g1 0 2 3 5 10 (by decide)
abbrev qlE := g3 3 11 7 9 5 10 (by decide)
abbrev qsm := R [2291,1135,2772,3380,2802,2326,3897,1304,280,2903,1298] (K qqe (K qqv (K qqh (K qqd (K qqi (K qjB (K qnr (K qjK (K q96 (K q0D (K qgZ (K qgX (K q7x (K q8a (K q7J (K qgQ (K qnn (K qit (K q0c (K qb0 (K q6c (K qjR (K qlE .nil))))))))))))))))))))))) (by decide +kernel)
abbrev qsn := R [1164,2290,41,1129,3419,3961,2772,3862,1304,280,6589,3415,2903] (K qqb (K qqe (K qqh (K qp7 (K q78 (K qsl (K qnb .nil))))))) (by decide +kernel)
abbrev qao := g1 5 10 11 12 13 (by decide)
abbrev qb2 := g1 6 10 11 12 13 (by decide)
abbrev q5d := (pk 8 11 12 13 (by decide)).2.2.2.2.2.1
abbrev q4O := (pk 7 8 11 12 (by decide)).2.2.1
abbrev q11 := (pk 1 8 11 12 (by decide)).2.2.1
abbrev q28 := (pk 2 8 11 12 (by decide)).2.2.1
abbrev qfc := g2 4 8 12 13 14 15 (by decide)
abbrev q7f := g1 1 2 4 8 12 (by decide)
abbrev q3G := (pk 4 8 11 12 (by decide)).2.2.1
abbrev q4u := (pk 6 8 11 12 (by decide)).2.2.1
abbrev q4n := (pk 6 7 8 11 (by decide)).2.1
abbrev q5x := (pk 10 11 12 13 (by decide)).2.2.2.2.2.1
abbrev qeJ := g2 3 8 12 13 14 15 (by decide)
abbrev q2R := (pk 3 8 9 12 (by decide)).2.2.1
abbrev q71 := g1 1 2 3 8 12 (by decide)
abbrev q2S := (pk 3 8 11 12 (by decide)).2.2.1
abbrev q36 := (pk 4 5 8 11 (by decide)).2.1
abbrev q7z := g1 1 3 4 5 10 (by decide)
abbrev qso := R [2288,1165,5496,4507] (K qqe (K qs9 (K qqf (K qql (K qqg (K qqb (K qry (K qqi (K qqv (K qqc (K qqd (K qqh (K qqu (K qs5 (K qao (K qb2 (K qbi (K qfe (K q5f (K qcG (K qd1 (K qeu (K q5d (K q4O (K q11 (K q28 (K qfc (K q7f (K q3G (K qfd (K q4u (K q4n (K qaP (K qaQ (K q5x (K qno (K qa8 (K q5w (K q5A (K qa9 (K qeJ (K q2R (K q71 (K q2S (K qdC (K qsb (K qsh (K qbJ (K q00 (K q36 (K qp7 (K qfi (K qn1 (K qna (K qa2 (K q75 (K q7z (K qjI (K qrX (K q8E (K qh1 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qhw := g3 1 11 2 7 5 10 (by decide)
abbrev q8j := g1 1 5 10 13 14 (by decide)
abbrev qo0 := g3 4 13 6 12 5 10 (by decide)
abbrev qsp := R [590,1270,2264,1677,3482,1674,5564,2903] (K qqu (K qh1 (K qhw (K q7z (K q8j (K qo0 .nil)))))) (by decide +kernel)
abbrev qq4 := g4 8 15 14 12 13 14 (by decide)
abbrev q0s := (pk 0 8 11 12 (by decide)).2.2.1
abbrev qgi := g4 0 11 8 1 4 6 (by decide)
abbrev qbK := g2 0 1 4 6 7 15 (by decide)
abbrev q9J := g1 4 6 11 13 14 (by decide)
abbrev qgR := g4 0 12 8 2 7 11 (by decide)
abbrev qsq := R [2770,2290,5496,4507] (K qs9 (K qqv (K qqe (K qql (K qqf (K qqd (K qqr (K qqu (K qqg (K qqh (K qqb (K qry (K qqi (K qbi (K q7b (K qq4 (K qao (K qb2 (K qcG (K qeu (K q5d (K qfe (K q4O (K qfc (K q3G (K qno (K qfd (K q4u (K q4n (K qaP (K q5w (K q5A (K qa9 (K qeJ (K q2R (K q71 (K q2S (K q5f (K qdC (K qaQ (K qsb (K q6J (K qs5 (K qd1 (K q11 (K q28 (K q7f (K q5x (K qa8 (K qsh (K qsn (K qso (K qe2 (K qpn (K qp7 (K qiS (K q3o (K q7g (K qbJ (K q00 (K q36 (K q0s (K qfi (K qa2 (K qjI (K q84 (K q8E (K q0T (K qgi (K qbK (K qfI (K qgK (K qbL (K q9J (K qgR (K qpO (K qsp (K qrX (K qgH (K q75 (K qk5 (K qn8 (K q4A (K qp9 (K qpC (K q9N (K q8S (K qiP .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q86 := g1 1 4 6 13 14 (by decide)
abbrev qsr := R [591,652,1265,1165,37,280,6589] (K qqb (K qry (K qgH (K qbs (K qpu (K qpO (K q86 (K qk4 .nil)))))))) (by decide +kernel)
abbrev qiQ := g4 2 11 8 3 4 10 (by decide)
abbrev q0r := (pk 0 8 9 12 (by decide)).2.2.1
abbrev q2n := (pk 3 4 6 10 (by decide)).2.2.2.2.2.2.2
abbrev q2Y := (pk 4 5 6 9 (by decide)).2.2.2.2.1
abbrev qga := g4 0 9 8 1 4 6 (by decide)
abbrev qge := g4 0 9 8 2 4 6 (by decide)
abbrev q7C := g1 1 3 4 6 10 (by decide)
abbrev qh9 := g3 1 9 2 7 3 6 (by decide)
abbrev qbG := g2 0 1 3 4 7 8 (by decide)
abbrev qss := R [2290,5496,4507] (K qqf (K qql (K qqg (K qqb (K qqv (K qry (K qqd (K qqi (K qqh (K qb2 (K q5d (K qbi (K qfc (K q3G (K qno (K qs5 (K qao (K qfe (K q5f (K qcG (K qd1 (K qeu (K q4O (K q11 (K q28 (K q7f (K qfd (K q4u (K q4n (K qaP (K qaQ (K q5x (K qa8 (K q5w (K q5A (K qa9 (K qeJ (K q2R (K q71 (K q2S (K qdC (K qsb (K qsh (K qbJ (K q0x (K q7k (K q00 (K q9P (K q6J (K qiQ (K q0r (K qfi (K qsn (K qiS (K q2n (K qso (K q1B (K qsq (K q2Y (K qnn (K qiu (K qjP (K qga (K qir (K qge (K qb0 (K q75 (K q9h (K q7C (K qnc (K qjR (K qsr (K qh9 (K q5X (K qfk (K qbG (K q7J (K ql7 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qnN := g4 4 12 8 5 7 9 (by decide)
abbrev q8e := g1 1 5 7 9 10 (by decide)
abbrev q6W := g1 1 2 3 7 9 (by decide)
abbrev qlY := g3 3 12 4 8 7 9 (by decide)
abbrev qgM := g4 0 12 8 2 3 4 (by decide)
abbrev qbU := g2 0 2 3 4 8 15 (by decide)
abbrev qmA := g3 3 13 4 12 7 11 (by decide)
abbrev qoK := g4 4 15 8 12 13 14 (by decide)
abbrev qst := R [5496,4507] (K qqi (K qqo (K qql (K qqw (K qqb (K qqd (K qqg (K qqe (K qqh (K qqv (K qqf (K qry (K qs5 (K q5d (K q5w (K qao (K qb2 (K qbi (K q5A (K qfi (K qfd (K qfe (K q5f (K qcG (K qeu (K qeJ (K qfc (K qaJ (K q4u (K q4O (K q2R (K q71 (K q2S (K q3G (K qnN (K q4n (K qp7 (K qdC (K qno (K qaQ (K qsb (K q6J (K qss (K qnr (K qjK (K qsm (K q8e (K qgZ (K q6W (K q6Y (K q66 (K qlY (K qfw (K qgM (K qbU (K qmA (K qoK .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qf9 := g2 4 8 9 10 11 12 (by decide)
abbrev q1I := (pk 2 4 8 12 (by decide)).2.2.2.2.1
abbrev q4f := (pk 5 10 11 12 (by decide)).2.2.2.2.1
abbrev qsu := R [2903,1304,5497] (K qqj (K qqe (K qqh (K qs9 (K qf9 (K q7e (K q1I (K qnR (K q4f (K q75 (K qjH .nil))))))))))) (by decide +kernel)
abbrev q3f := (pk 4 5 10 11 (by decide)).2.2.2.1
abbrev q5o := (pk 9 10 11 12 (by decide)).2.2.2.2.1
abbrev qeH := g2 3 8 9 10 11 12 (by decide)
abbrev q1p := (pk 2 3 8 12 (by decide)).2.2.2.2.1
abbrev qjE := g4 2 12 8 3 9 11 (by decide)
abbrev q9n := g1 3 9 11 13 14 (by decide)
abbrev q3d := (pk 4 5 9 11 (by decide)).2.1
abbrev qav := g1 5 11 12 13 14 (by decide)
abbrev q4I := (pk 6 10 12 13 (by decide)).2.1
abbrev qi2 := g4 1 12 8 2 7 9 (by decide)
abbrev q14 := (pk 2 3 4 6 (by decide)).1
abbrev qsv := R [1163,1304,4507] (K qqx (K qqh (K qqg (K qqj (K qqv (K qs9 (K qqd (K qqc (K qqi (K qql (K qry (K qqb (K qqe (K qqo (K qqu (K qqf (K qqt (K qst (K qsu (K q3f (K q5o (K qeH (K q70 (K q1p (K qmo (K q72 (K qjE (K q9n (K q5p (K qfh (K qf9 (K q7e (K q1I (K qnV (K q7g (K qjO (K q3d (K qnK (K qpb (K q5d (K q5b (K q27 (K qs5 (K q1r (K qdJ (K qic (K qjH (K qiu (K qiD (K qio (K qav (K qa9 (K q1X (K qfi (K qcG (K qd1 (K qpE (K q4I (K qpa (K qpF (K qaJ (K qa2 (K qjJ (K qiA (K qjB (K q8G (K qi2 (K qgQ (K qli (K qh1 (K q6J (K q5Q (K q14 (K qfH (K qjz (K q7Q .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q21 := (pk 2 7 9 12 (by decide)).2.2.1
abbrev q8v := g1 2 4 6 10 11 (by decide)
abbrev qsw := R [590,2296,1674,3417,3419,3892,3414,280,6589,1304] (K qql (K qqo (K qqf (K qry (K qqu (K qqt (K q6J (K qfi (K qaJ (K q7x (K qgQ (K q21 (K qeq (K qo9 (K q8v (K q8G (K q14 (K qh1 (K qjA (K q5Q (K q7R (K qfH .nil)))))))))))))))))))))) (by decide +kernel)
abbrev qk6 := g3 2 13 7 12 4 10 (by decide)
abbrev qsx := R [1173,2393,2395,1272,591,3864,6589,37] (K qry (K qiV (K qk6 (K qbs (K qpO .nil))))) (by decide +kernel)
abbrev qap := g1 5 10 11 13 14 (by decide)
abbrev q0X := (pk 1 5 6 10 (by decide)).2.2.2.1
abbrev qix := g3 2 10 7 9 3 4 (by decide)
abbrev q8V := g1 3 4 10 13 14 (by decide)
abbrev qoa := g3 4 13 7 12 10 11 (by decide)
abbrev qnz := g3 4 12 7 8 10 11 (by decide)
abbrev qsy := R [2772,792,280,3864,5530,693,6589,37,1304,5497] (K qqj (K qqg (K qs9 (K qql (K qqo (K qqb (K qqe (K qqv (K qqf (K qqh (K qry (K qpF (K qpa (K qfi (K qaJ (K qsu (K q3f (K qap (K q5o (K qeH (K q70 (K q1p (K qmo (K q72 (K qjE (K q9n (K q5p (K qfh (K qa9 (K q0X (K qa8 (K qgW (K qgZ (K qjB (K qjK (K qli (K q8K (K q6J (K qjv (K qsw (K qi2 (K qgH (K qix (K q8V (K q8U (K qsx (K q7h (K qoa (K qnz (K qpO (K qda .nil))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qeb := g2 2 4 8 10 11 12 (by decide)
abbrev qaO := g1 6 7 10 13 14 (by decide)
abbrev qjN := g4 2 12 8 4 8 11 (by decide)
abbrev qnm := g4 4 11 8 5 6 7 (by decide)
abbrev qnP := g4 4 12 8 5 7 11 (by decide)
abbrev qdz := g2 2 3 8 10 11 12 (by decide)
abbrev q8k := g1 1 5 11 12 13 (by decide)
abbrev q9c := g1 3 5 11 12 13 (by decide)
abbrev q0Z := (pk 1 5 10 11 (by decide)).2.2.2.1
abbrev q2H := (pk 3 5 7 11 (by decide)).2.2.2.1
abbrev q3z := (pk 4 7 9 12 (by decide)).2.2.2.2.1
abbrev q1K := (pk 2 4 9 12 (by decide)).2.2.1
abbrev qgP := g4 0 12 8 2 4 9 (by decide)
abbrev q5S := g1 0 1 3 5 6 (by decide)
abbrev qgI := g4 0 12 8 1 3 4 (by decide)
abbrev qfy := g3 0 7 2 4 1 3 (by decide)
abbrev qmz := g3 3 13 4 12 7 10 (by decide)
abbrev q7V := g1 1 3 7 10 11 (by decide)
abbrev qsz := R [2936,1304,4507] (K qqw (K qqg (K qqj (K qqx (K qqv (K qqi (K qql (K qqo (K qqe (K qqd (K qqf (K qqh (K qry (K qsv (K q5K (K qst (K qsu (K qf9 (K q7e (K qeb (K qn6 (K q5o (K qeH (K q70 (K q1p (K qmo (K q72 (K qjE (K q9n (K q5p (K qfh (K qaO (K q1I (K q5d (K qjN (K qnm (K qaP (K qnP (K qnV (K q7g (K qdz (K q5b (K q8k (K q9c (K qav (K q0Z (K q2H (K qfi (K qfj (K qfe (K qcG (K qd1 (K qaJ (K qpF (K qsy (K qlj (K qn5 (K q6J (K qjK (K q3z (K q7c (K qgX (K qjw (K q1K (K qgP (K qnU (K qlf (K q7H (K qek (K q5S (K qgI (K qfy (K qmz (K q7V .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qsA := R [2773,1711,3892,280,6589,1129,1304,5497] (K qqf (K qqg (K qqj (K qqe (K qqx (K qqv (K qql (K qqo (K qqd (K qqh (K qry (K qfi (K qaJ (K qf9 (K q7e (K qeb (K qn6 (K q5o (K qeH (K q70 (K q1p (K qmo (K q72 (K qjE (K q9n (K q5p (K qfh (K qaO (K q1I (K qnV (K q7g (K qn5 (K qjK (K q3z (K q7c (K qgX (K qjw (K q1K (K qgP (K qnU (K qlf (K q7H (K qek (K q5S (K qgI (K qfy (K qmz (K q7V .nil)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q7o := g1 1 2 5 7 11 (by decide)
abbrev qjQ := g4 2 12 8 5 7 9 (by decide)
abbrev q8l := g1 1 5 11 13 14 (by decide)
abbrev q87 := g1 1 4 7 9 10 (by decide)
abbrev qo6 := g3 4 13 7 12 5 11 (by decide)
abbrev qsB := R [6589,1304,4507] (K qqx (K qqd (K qqi (K qqw (K qqj (K qqf (K qql (K qqo (K qqb (K qqe (K qqh (K qqv (K qqg (K qs9 (K qry (K qst (K qeH (K q70 (K q1p (K qsz (K qml (K q6J (K qf9 (K q7e (K q1I (K q5d (K qjN (K qnm (K qaP (K qnP (K qsv (K q0y (K q7o (K q5K (K q0z (K qsu (K q5b (K qfi (K qfj (K qfe (K qcG (K qd1 (K qaJ (K qpa (K qpF (K qny (K qjQ (K q96 (K qsA (K q8c (K qsy (K qgZ (K q0Z (K q69 (K qjK (K q8l (K q0a (K q8K (K q87 (K qgL (K qda (K qo6 (K qpO .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qks := g4 2 13 8 4 9 12 (by decide)
abbrev qkv := g4 2 13 8 7 9 12 (by decide)
abbrev qoF := g3 4 14 9 13 6 11 (by decide)
abbrev qkj := g4 2 13 8 3 4 9 (by decide)
abbrev qsC := R [1306,1717,5052,3897,2261,3453,5019,3419,3892,1129,2937,1171] (K qqh (K qqf (K qko (K qks (K qkv (K q79 (K qiy (K qoF (K q6S (K qkj (K qm1 .nil))))))))))) (by decide +kernel)
abbrev q5R := g1 0 1 3 4 6 (by decide)
abbrev qsD := R [1307,1679,623,1676,4541,2289] (K qry (K q2o (K qcQ (K qcr (K qh7 (K qfT (K q5R .nil))))))) (by decide +kernel)
abbrev q52 := (pk 7 9 12 13 (by decide)).1
abbrev qmQ := g4 3 13 8 7 9 12 (by decide)
abbrev qe4 := g2 2 4 7 9 12 13 (by decide)
abbrev qsE := R [3897,2261,1676,1818,3453,1167,5019,4541,1709,3419,2289,3892,3995,1129,2937,2902,1171] (K qry (K qqh (K q52 (K qmQ (K qe4 (K q7T (K q8K (K qda (K qpN (K qsD (K qko (K qsC (K qgT (K q7N .nil)))))))))))))) (by decide +kernel)
abbrev qi6 := g4 1 13 2 3 7 9 (by decide)
abbrev qmb := g3 3 12 7 9 5 11 (by decide)
abbrev qmG := g3 3 13 7 8 6 10 (by decide)
abbrev qsF := R [623,78,602,80,3899,618,3896,3866,3419,3414,2937] (K qqt (K qi6 (K qmb (K q5V (K qfH (K qfT (K q7R (K qmG .nil)))))))) (by decide +kernel)
abbrev qkp := g4 2 13 8 4 7 9 (by decide)
abbrev q2c := (pk 2 8 13 14 (by decide)).2.2.2.2.1
abbrev qbF := g2 0 1 2 13 14 15 (by decide)
abbrev q5Z := g1 0 1 3 7 11 (by decide)
abbrev q7U := g1 1 3 7 9 12 (by decide)
abbrev qmt := g3 3 13 4 8 7 9 (by decide)
abbrev qsG := R [3899,618,617,3896,1782,3866,2330,1167,4541,3419,1265,3414,2937,37] (K qs9 (K qry (K qnB (K qkp (K q2c (K qcr (K qbF (K q0k (K qsF (K q5Z (K q7U (K qfS (K qmt .nil))))))))))))) (by decide +kernel)
abbrev qhM := g3 1 12 2 8 5 11 (by decide)
abbrev qmw := g3 3 13 4 9 6 10 (by decide)
abbrev qsH := R [1307,2362,618,617,4541,3419,1265,3414,2937,1304,1298] (K qry (K qqg (K qqt (K qcQ (K qcr (K qhM (K qhb (K q0k (K q8l (K qmv (K qmw (K q5V (K q7R (K qfH .nil)))))))))))))) (by decide +kernel)
abbrev qb9 := g1 6 11 12 13 14 (by decide)
abbrev qac := g1 5 6 11 14 15 (by decide)
abbrev qf6 := g2 4 7 8 13 14 15 (by decide)
abbrev qjD := g4 2 12 8 3 7 11 (by decide)
abbrev qnw := g3 4 12 6 9 5 11 (by decide)
abbrev qaK := g1 6 7 9 13 14 (by decide)
abbrev qej := g2 2 4 9 13 14 15 (by decide)
abbrev qkr := g4 2 13 8 4 7 12 (by decide)
abbrev qlU := g3 3 12 4 7 6 11 (by decide)
abbrev qlT := g3 3 12 4 7 5 11 (by decide)
abbrev qsI := R [2772,3864,1304,4507] (K qqg (K qqi (K qqd (K qqj (K qqe (K qqh (K qqb (K qs9 (K qqv (K qqo (K qry (K qqf (K qst (K qf9 (K q7e (K qsz (K qny (K q1B (K qpF (K qpa (K q1I (K qsB (K qb9 (K qnM (K qnK (K qaR (K qeH (K q70 (K q1p (K qml (K q6J (K qsv (K q5K (K qsu (K q5o (K qmo (K q72 (K qjE (K q9n (K q5p (K qfh (K q5d (K qjN (K qnm (K qaP (K qnV (K q7g (K qcE (K qs5 (K qa9 (K qa6 (K q8c (K q90 (K qff (K qpX (K qq5 (K qgW (K qgZ (K qac (K qdC (K qef (K qf6 (K qpd (K qjD (K qnw (K qir (K q8G (K qsE (K qnB (K qis (K q1C (K qgf (K qh0 (K qg7 (K qh2 (K qsG (K qaK (K qej (K qsH (K qko (K qkr (K qlU (K qlT (K q6V (K q5V (K qkk (K qfo (K q7R .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qor := g4 4 13 9 5 7 10 (by decide)
abbrev q5a := (pk 8 9 13 14 (by decide)).2.2.2.2.1
abbrev qiC := g4 2 10 8 3 5 6 (by decide)
abbrev qoo := g4 4 13 8 7 10 12 (by decide)
abbrev qkq := g4 2 13 8 4 7 10 (by decide)
abbrev qmc := g3 3 12 7 10 5 11 (by decide)
abbrev qkl := g4 2 13 8 3 7 10 (by decide)
abbrev qsJ := R [1709,1306,5053,1678,5531,2773,2774,1129,2937,3931,1300,2328,5497] (K qqm (K qqj (K qqe (K qry (K qqw (K qqf (K qqh (K qqv (K qnV (K q7g (K qej (K qor (K qf9 (K q7e (K q5a (K qef (K qcE (K qlf (K qiC (K qld (K qgc (K q6S (K qnU (K qoo (K qkq (K q8f (K qmc (K qgZ (K qkl (K q67 (K qfw .nil))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qsK := R [1166,619,2804,2328,5497] (K qqh (K q7c (K qgX (K qnU (K q97 .nil))))) (by decide +kernel)
abbrev qnC := g3 4 12 7 10 5 11 (by decide)
abbrev qkw := g4 2 13 8 7 10 12 (by decide)
abbrev qsL := R [1306,1749,5053,590,1678,5531,2291,2773,2774,1129,2937,1162,3931,1300,2328,5497] (K qqj (K qqe (K qqh (K qry (K qqw (K qs9 (K qnV (K q7g (K qej (K qor (K qcE (K qsJ (K q7K (K q2B (K qsK (K qgf (K qkq (K qfk (K qnC (K q5Y (K qkw (K qho .nil)))))))))))))))))))))) (by decide +kernel)
abbrev qsM := R [1708,80,1747,2774,1162,5499] (K q7K (K q2B (K qrf .nil))) (by decide +kernel)
abbrev qb5 := g1 6 10 12 13 14 (by decide)
abbrev q39 := (pk 4 5 8 12 (by decide)).2.2.2.2.1
abbrev qoq := g4 4 13 9 5 6 10 (by decide)
abbrev q9k := g1 3 6 10 13 14 (by decide)
abbrev qsN := R [5053,3864,1304,4507] (K qqx (K qqv (K qqg (K qs9 (K qqf (K qqi (K qqj (K qqe (K qqh (K qqm (K qqw (K qqd (K qry (K qsv (K q5K (K qst (K qcE (K qpF (K q0y (K qf9 (K q7e (K q1I (K qsB (K qb9 (K qnM (K q7l (K qsI (K qiB (K qg7 (K qs5 (K qeH (K q70 (K q1p (K qsz (K qml (K q6J (K qn5 (K qis (K qnL (K qb5 (K q5d (K qjN (K q36 (K q39 (K qoV (K q3Q (K qsu (K qap (K qeb (K qn6 (K q5o (K qmo (K q72 (K qjE (K q9n (K q5p (K qfh (K qaO (K qnV (K q7g (K q5b (K q27 (K q5a (K qej (K qor (K qoq (K q9k (K q2K (K qsL (K qcQ (K qcr (K qhg (K q67 (K qsM (K qlf (K qld (K qfZ (K qnU (K qfC (K q8f .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q3A := (pk 4 7 9 13 (by decide)).2.2.2.2.1
abbrev q2w := (pk 3 5 6 7 (by decide)).1
abbrev qaL := g1 6 7 10 11 14 (by decide)
abbrev qmP := g4 3 13 8 5 7 10 (by decide)
abbrev qsO := R [1709,3864,1304,4507] (K qqg (K qqx (K qqv (K qqi (K qqh (K qs9 (K qqf (K qqo (K qqd (K qqt (K qqe (K qqj (K qry (K qst (K qpF (K qsI (K qn5 (K qsN (K qaK (K q3A (K qs5 (K qeH (K q70 (K q1p (K qsz (K qml (K q6J (K qis (K qf9 (K q7e (K q1I (K q5d (K qjN (K q36 (K q39 (K qoV (K q3Q (K qsB (K qb9 (K qnM (K qeb (K qn6 (K q5o (K qmo (K q72 (K qjE (K q9n (K q5p (K qfh (K qaO (K qnV (K q2w (K qlf (K qld (K qkj (K qnU (K qaL (K qpX (K qdC (K qcQ (K qcr (K qmP (K qhg (K qfZ (K q8f (K q67 (K qfC .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q92 := g1 3 5 6 11 14 (by decide)
abbrev q4F := (pk 6 10 11 14 (by decide)).2.2.2.2.2.1
abbrev qom := g4 4 13 8 5 7 10 (by decide)
abbrev qok := g4 4 13 8 5 6 9 (by decide)
abbrev q9i := g1 3 6 9 13 14 (by decide)
abbrev qsP := R [3864,1304,4507] (K qs9 (K qqf (K qqx (K qqv (K qqg (K qqi (K qqh (K qqb (K qqo (K qqe (K qqj (K qqw (K qqd (K qry (K qst (K qf9 (K q7e (K q1I (K qsB (K qb9 (K qnM (K qsv (K qsu (K qap (K qeb (K qn6 (K q5o (K qeH (K q70 (K q1p (K qmo (K q72 (K qjE (K q9n (K q5p (K qfh (K qaO (K q5d (K qjN (K q36 (K q39 (K qoV (K qpa (K qpF (K qsI (K q3Q (K qn5 (K qsN (K qaK (K qsO (K q7K (K q92 (K q4F (K qpX (K qef (K qom (K qok (K qsK (K q9i (K qkp (K qsM (K qcr .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qdl := g2 2 3 5 6 7 15 (by decide)
abbrev q6v := g1 0 3 5 9 10 (by decide)
abbrev qnW := g3 4 13 6 8 5 11 (by decide)
abbrev qsQ := R [1131,2939,4541,72,1709,1264,1129,2868,3380] (K qqv (K qry (K qs9 (K qqc (K qim (K qdl (K q6v (K qpz (K qfq (K qnW (K qip (K qig (K q8E .nil))))))))))))) (by decide +kernel)
abbrev qmr := g3 3 13 4 8 5 11 (by decide)
abbrev qfW := g4 0 8 7 1 3 4 (by decide)
abbrev qkg := g4 2 13 7 4 9 12 (by decide)
abbrev q60 := g1 0 1 3 9 10 (by decide)
abbrev q9o := g1 3 9 12 13 14 (by decide)
abbrev qhK := g3 1 12 2 8 3 9 (by decide)
abbrev qsR := R [4541,1307,240,617,1709,1264,3867,6588,1129,2937,2868,1171,3380,1844,1304,1169] (K qqc (K qry (K qqg (K qqf (K qg5 (K qil (K q6k (K qef (K q4Y (K qcQ (K qco (K qhM (K q8l (K qsQ (K q6S (K qmr (K qm1 (K qfW (K qkg (K q60 (K q9o (K qhK .nil)))))))))))))))))))))) (by decide +kernel)
abbrev q4h := (pk 5 10 11 14 (by decide)).2.2.2.2.2.1
abbrev qaq := g1 5 10 11 14 15 (by decide)
abbrev q8h := g1 1 5 10 11 14 (by decide)
abbrev qbz := g2 0 1 2 8 13 15 (by decide)
abbrev qg3 := g3 0 9 7 8 1 5 (by decide)
abbrev q6a := g1 0 1 5 11 14 (by decide)
abbrev qsS := R [1307,240,4989,617,1709,1264,3867,6588,1129,2937,37,2902,2868,1171,3380,1844,1304,1169] (K qqe (K qqj (K qqk (K qqc (K qsR (K qpX (K q4h (K qaq (K q8h (K qq1 (K q0Y (K qbz (K qg3 (K qhM (K q6a .nil))))))))))))))) (by decide +kernel)
abbrev q8P := g1 3 4 9 11 14 (by decide)
abbrev q20 := (pk 2 7 8 13 (by decide)).2.2.2.2.2.2.1
abbrev q1J := (pk 2 4 8 13 (by decide)).2.2.2.2.1
abbrev qg2 := g3 0 9 7 8 1 2 (by decide)
abbrev qjT := g4 2 12 8 9 10 11 (by decide)
abbrev q8N := g1 3 4 8 13 14 (by decide)
abbrev q99 := g1 3 5 10 11 14 (by decide)
abbrev qhp := g3 1 10 2 9 3 5 (by decide)
abbrev qfX := g4 0 8 7 3 4 6 (by decide)
abbrev qns := g3 4 12 6 8 5 9 (by decide)
abbrev qsT := R [4540,240,1304,4507] (K qqi (K qs9 (K qqv (K qqd (K qqf (K qqe (K qqj (K qqh (K qqc (K qqu (K qsP (K q4V (K qst (K qf9 (K q7e (K qeH (K q70 (K q1p (K qmo (K q1I (K qnK (K qpb (K qnV (K q7g (K q5d (K qjN (K q36 (K q39 (K qoV (K qsu (K qsv (K q5K (K qsz (K qml (K q6J (K qsB (K q1X (K q0y (K qb9 (K qnM (K q7l (K qiq (K q8Z (K qil (K q7H (K q5o (K qjO (K q8P (K qsS (K q20 (K q1J (K qg2 (K q6r (K q3R (K q3d (K qjT (K qpX (K q8N (K qa6 (K qaq (K q99 (K qfW (K qnS (K qhp (K q5V (K q78 (K qm1 (K qip (K qkg (K q8E (K qan (K qq7 (K qd6 (K qfX (K qpx (K qns .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q7O := g1 1 3 5 11 14 (by decide)
abbrev qpy := g4 6 15 7 8 12 14 (by decide)
abbrev qsU := R [5500,4509,1274,594,240,2772,1264,6588,1129,2937,2902,2227,1332,2328,5497] (K qqv (K qqd (K qqe (K qqy (K qqh (K qqc (K qqu (K qnV (K qil (K q6r (K q7g (K qnK (K qpb (K qa6 (K q4h (K qaq (K q99 (K qnS (K q5D (K qhp (K q78 (K q7O (K qip (K qm1 (K q8E (K qkg (K qd6 (K qfX (K qan (K qpy (K qns .nil))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q5g := (pk 8 12 13 14 (by decide)).2.2.2.2.2.2.2
abbrev q9d := g1 3 5 11 13 14 (by decide)
abbrev qsV := R [240,1304,4507] (K qqi (K qqv (K qqd (K qs9 (K qqj (K qqh (K qqc (K qqe (K qqg (K qqf (K qst (K q5o (K qf9 (K q7e (K q1I (K qnV (K q7g (K qjO (K qeH (K q70 (K q1p (K qsz (K qml (K q6J (K qsP (K q1X (K qil (K q8P (K q7H (K qnK (K qpb (K qsv (K q0y (K qsB (K qb9 (K qnM (K q7l (K qiq (K q3R (K q8Z (K q4V (K q5K (K qsu (K q3d (K q5d (K qjN (K q36 (K q39 (K qoV (K qmo (K qjT (K qg5 (K qg2 (K qsS (K q20 (K qsT (K q5g (K qsU (K qq5 (K qkg (K qm1 (K q9d (K q6S (K qsQ .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q01 := (pk 0 1 2 7 (by decide)).1
abbrev qbO := g2 0 1 7 8 12 13 (by decide)
abbrev qcz := g2 0 7 8 10 11 13 (by decide)
abbrev qcB := g2 0 7 8 12 13 15 (by decide)
abbrev qhr := g3 1 10 7 8 3 5 (by decide)
abbrev qsW := R [1304,4507] (K qqg (K qqh (K qs9 (K qqf (K qqc (K qqx (K qry (K qqe (K qqj (K qqk (K qst (K qf9 (K q7e (K qeH (K q70 (K q5o (K q1p (K q1I (K qnV (K q7g (K qjO (K qsu (K qap (K qsv (K q5K (K qsz (K qml (K q6J (K qsP (K q4V (K q1X (K q6k (K q7w (K qil (K q01 (K q8P (K qbO (K qsV (K qcz (K qcB (K qcC (K qpX (K q4h (K qaq (K q99 (K qq1 (K qq7 (K qhr (K q4Z (K q7O (K qbw (K qm1 (K qkg .nil))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qeg := g2 2 4 9 10 11 12 (by decide)
abbrev qaE := g1 6 7 8 13 14 (by decide)
abbrev q4X := (pk 7 8 12 13 (by decide)).2.2.2.2.2.2.1
abbrev qeM := g2 4 5 6 7 12 13 (by decide)
abbrev qcS := g2 1 3 4 7 12 13 (by decide)
abbrev q0L := (pk 1 2 8 9 (by decide)).2.2.2.1
abbrev qjt := g4 2 12 7 9 10 11 (by decide)
abbrev qjp := g4 2 12 7 4 9 11 (by decide)
abbrev qsX := R [1264,1171,1129,4540,4507] (K qry (K qqi (K qqj (K qqb (K qqv (K qqd (K qqh (K qqc (K qqe (K qqu (K qqk (K qs9 (K qst (K qeg (K qd2 (K qaE (K q4X (K qeM (K qpb (K qpX (K qsW (K qeu (K qav (K qf9 (K q7e (K q5o (K qs5 (K q7w (K q1B (K qil (K q8J (K qn1 (K q7H (K qcS (K q3S (K q3R (K q8A (K qa6 (K qio (K qnH (K q75 (K q5K (K q78 (K qnF (K qby (K qbu (K qip (K q4h (K qaq (K q99 (K q0L (K qjt (K qjp (K q8E (K qhp (K q8P (K qd6 (K qig (K q7O (K qq1 (K qnu (K qm1 (K q4Z (K qpx (K qbw (K qq7 (K qkg .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q0q := (pk 0 5 6 10 (by decide)).2.2.2.1
abbrev qfA := g3 0 7 2 4 5 6 (by decide)
abbrev qa3 := g1 5 6 9 12 14 (by decide)
abbrev qoi := g4 4 13 7 6 9 12 (by decide)
abbrev qdd := g2 2 3 4 7 13 15 (by decide)
abbrev qsY := R [2772,4031,592,72,5019,5020,693,181,2259,1129,3865,4507] (K qqv (K qqc (K qs5 (K q0q (K q0X (K qfA (K qhg (K qdZ (K qa3 (K q8J (K qoi (K qdd .nil)))))))))))) (by decide +kernel)
abbrev q19 := (pk 2 3 4 9 (by decide)).1
abbrev qdD := g2 2 3 9 10 11 12 (by decide)
abbrev qeo := g2 2 7 8 12 14 15 (by decide)
abbrev q59 := (pk 8 9 12 14 (by decide)).2.2.2.2.1
abbrev q8R := g1 3 4 9 12 14 (by decide)
abbrev qcg := g2 0 2 4 9 12 13 (by decide)
abbrev q6H := g1 0 5 10 11 14 (by decide)
abbrev qfK := g4 0 7 2 3 4 6 (by decide)
abbrev qel := g2 2 7 8 10 11 12 (by decide)
abbrev qeh := g2 2 4 9 11 14 15 (by decide)
abbrev qls := g3 3 11 4 9 7 10 (by decide)
abbrev q7S := g1 1 3 7 8 9 (by decide)
abbrev qn2 := g3 4 10 7 8 5 6 (by decide)
abbrev qlh := g3 3 10 7 8 5 6 (by decide)
abbrev qsZ := R [4989,592,5019,2902,1682,1171,1129,3865,4540,4507] (K qqh (K qqx (K qqu (K qqb (K qqv (K qqy (K qql (K qqj (K qqe (K qqk (K qqf (K qqc (K qqd (K qs5 (K qst (K q19 (K qdD (K qpX (K q99 (K q2I (K qhc (K qsX (K qaq (K q5D (K qeo (K q59 (K q8R (K qcg (K q8h (K q6H (K qaE (K q4X (K qeM (K qpb (K qcj (K qeg (K q6r (K qfK (K q8E (K qel (K qf9 (K q7e (K qeb (K qn6 (K qaL (K qeh (K qq1 (K qls (K q4Z (K q6X (K qds (K q7S (K qsY (K qn2 (K qlh (K qdZ (K q5S (K qfy .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qeW := g2 4 5 7 8 13 15 (by decide)
abbrev q8x := g1 2 5 7 8 9 (by decide)
abbrev qe1 := g2 2 4 7 8 13 15 (by decide)
abbrev q3x := (pk 4 7 8 13 (by decide)).2.2.2.2.1
abbrev qce := g2 0 2 4 8 13 15 (by decide)
abbrev q6P := g1 1 2 3 5 6 (by decide)
abbrev q1d := (pk 2 3 5 7 (by decide)).1
abbrev qoS := g3 5 12 7 8 6 11 (by decide)
abbrev qt0 := R [2771,4543,3867,1129,4507] (K qqj (K qqe (K qry (K qqi (K qqw (K qqd (K qqh (K qqf (K qqc (K qeW (K q95 (K q8x (K qsW (K qeu (K qb9 (K qst (K qf9 (K q7e (K qn1 (K qe1 (K q3x (K qgX (K qdi (K qce (K ql8 (K q6P (K q7K (K q5S (K q1d (K qoS (K qfy (K qds (K q7S .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qdc := g2 2 3 4 7 12 13 (by decide)
abbrev q1b := (pk 2 3 5 6 (by decide)).2.2.1
abbrev qcl := g2 0 2 7 8 13 15 (by decide)
abbrev qdo := g2 2 3 6 9 12 13 (by decide)
abbrev qt1 := R [1131,39,1715,4543,3867,5019,1129,4507] (K qqi (K qqd (K qqv (K qqh (K qqc (K qry (K qqt (K qqe (K qqj (K qs9 (K q4X (K qst (K qeM (K qpb (K qt0 (K q8a (K qgZ (K qe1 (K q8J (K qdc (K q3R (K q8Z (K qsW (K qeu (K qav (K qs5 (K q1b (K qim (K qcl (K qep (K qfF (K qfH (K qpX (K q7Q (K qa6 (K qdo (K qnH (K qnw (K q7C (K qir .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qt2 := R [4540,4509,3865,2902,1171,1129,4507] (K qqe (K qqj (K qqy (K qpX (K qsX (K qaq (K qeo (K q5D .nil)))))))) (by decide +kernel)
abbrev qt3 := R [4541,1719,3867,5019,1171,1129,2937] (K qqc (K qry (K qep (K q4Y (K q6k (K qil (K qco (K qm1 (K qkg .nil))))))))) (by decide +kernel)
abbrev qdu := g2 2 3 7 8 13 15 (by decide)
abbrev qbI := g2 0 1 3 7 12 13 (by decide)
abbrev qmj := g4 3 12 7 6 10 11 (by decide)
abbrev qt4 := R [39,1715,4543,3867,5019,2902,1171,1129,4507] (K qqc (K qqd (K qqv (K qqh (K qry (K qqi (K qs9 (K qqe (K qqj (K qql (K qqt (K qqf (K qsW (K qeu (K qav (K qst (K q4X (K qeM (K qpb (K qt0 (K q8a (K qgZ (K qe1 (K qny (K qgW (K qdu (K q7S (K q3R (K qbI (K qt1 (K q6S (K qt3 (K qpX (K qsX (K qt2 (K qa6 (K qcl (K q59 (K qmj (K qfH (K qa3 (K q6U (K q7Q (K qdo .nil)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q08 := (pk 0 1 3 5 (by decide)).2.2.2.1
abbrev q5u := (pk 9 11 12 14 (by decide)).2.2.2.2.2.2.2
abbrev qt5 := R [618,72,4543,592,3867,5019,2902,1171,1129,4507] (K qqd (K qqv (K qqh (K qry (K qqi (K qs9 (K qqe (K qqj (K qqy (K qqu (K qsW (K qeu (K qav (K qst (K q4X (K qeM (K qpb (K qt0 (K q8a (K qgZ (K qe1 (K qny (K q3R (K q4Z (K q4a (K qeg (K qd2 (K qs5 (K q7M (K qt4 (K q5Q (K q08 (K q5V (K qhb (K q69 (K qt3 (K q6r (K qsZ (K qpX (K qsX (K q5u (K q6H (K qcl (K qsY (K qfK (K q8E .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q4b := (pk 5 9 10 11 (by decide)).2.2.2.2.2.2.1
abbrev q0u := (pk 1 2 3 5 (by decide)).2.2.2.2.2.1
abbrev q2J := (pk 3 5 9 11 (by decide)).2.2.2.1
abbrev qt6 := R [72,4543,592,3867,5019,2902,1171,1129,4507] (K qqd (K qqe (K qqh (K qry (K qqi (K qs9 (K qqf (K qqv (K qqg (K qsW (K qeu (K qav (K qst (K q4X (K qeM (K qpb (K qt0 (K q8a (K qgZ (K qe1 (K qny (K q8Z (K q4b (K q4a (K qs5 (K qt5 (K q0u (K qh2 (K qhc (K qcJ (K q2J (K qsX (K q9d (K qsQ .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q5h := (pk 8 12 13 15 (by decide)).1
abbrev q0d := (pk 0 2 4 7 (by decide)).2.2.1
abbrev qt7 := R [4543,592,3867,5019,2902,1171,1129,4507] (K qqj (K qqi (K qqd (K qqe (K qqh (K qqv (K qs9 (K qry (K qst (K q4X (K qeM (K qpb (K qsW (K qeu (K qav (K q2a (K qf9 (K q7e (K q5h (K qt0 (K q8a (K qgZ (K qe1 (K qny (K qt6 (K q0e (K q0d (K qcr (K qck (K qsX .nil)))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qcc := g2 0 2 4 8 12 13 (by decide)
abbrev qt8 := R [73,78,3927,4507] (K qqj (K qqe (K qqh (K qst (K qf9 (K q7e (K q0d (K qcc (K q7c (K qnU .nil)))))))))) (by decide +kernel)
abbrev qeU := g2 4 5 7 8 12 13 (by decide)
abbrev q1z := (pk 2 4 7 8 (by decide)).2.2.2.1
abbrev qdg := g2 2 3 4 8 12 13 (by decide)
abbrev qt9 := R [1166,72,3865,3380,1129,4507] (K qqj (K qqe (K qqw (K qqv (K qqh (K qqf (K qqc (K qeU (K q95 (K q8x (K qst (K qf9 (K q7e (K q1z (K qgZ (K qgX (K q3v (K q8a (K qdg (K ql8 (K q6P (K q5S (K q1d (K qfy (K qds (K q7S .nil)))))))))))))))))))))))))) (by decide +kernel)
abbrev qnG := g4 4 12 7 6 9 11 (by decide)
abbrev q8u := g1 2 4 6 9 10 (by decide)
abbrev qdn := g2 2 3 6 9 11 12 (by decide)
abbrev qta := R [3383,2296,590,78,3380,1129,4985] (K qqd (K qqv (K qqu (K qqt (K qd2 (K qnG (K q8u (K q8E (K q14 (K qh1 (K qdn (K q5Q (K q7Q (K qfH .nil)))))))))))))) (by decide +kernel)
abbrev qtb := R [2902,1171,4989,592,6590,4540,1129,4507] (K qqb (K qqj (K qqe (K qqk (K qpX (K qaE (K qaq (K qq1 (K qq7 (K qt7 .nil)))))))))) (by decide +kernel)
abbrev q2h := (pk 3 4 5 10 (by decide)).2.2.2.2.2.1
abbrev qtc := R [2228,618,1679,78,1674] (K q2h (K q7z (K q5U (K qfF .nil)))) (by decide +kernel)
abbrev qen := g2 2 7 8 12 13 15 (by decide)
abbrev q0i := (pk 0 2 6 7 (by decide)).1
abbrev q6j := g1 0 2 6 9 10 (by decide)
abbrev qfs := g3 0 7 1 2 5 6 (by decide)
abbrev qa1 := g1 5 6 9 11 14 (by decide)
abbrev q1v := (pk 2 4 6 9 (by decide)).1
abbrev qtd := R [3865,1265,4540,1129,4507] (K qqj (K qqb (K qqe (K qqx (K qqq (K qqc (K qqd (K qqv (K qqh (K qst (K qel (K qaE (K q4X (K qeM (K qpb (K qf9 (K q7e (K qeb (K qn6 (K qpX (K qaL (K qd2 (K qsW (K q5o (K qcj (K qcJ (K qen (K q0i (K q6j (K qt8 (K qt9 (K qdZ (K q8J (K qn1 (K qn2 (K qdc (K q6F (K q8Z (K qfs (K qh2 (K qby (K qta (K qa6 (K qa1 (K qnH (K q78 (K qtc (K q1v (K qnF (K qtb .nil)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qeZ := g2 4 5 7 10 11 12 (by decide)
abbrev qaD := g1 6 7 8 12 14 (by decide)
abbrev qb4 := g1 6 10 11 14 15 (by decide)
abbrev qee := g2 2 4 8 12 14 15 (by decide)
abbrev qnT := g4 4 12 8 7 9 11 (by decide)
abbrev qaI := g1 6 7 9 11 14 (by decide)
abbrev qte := R [3864,4540,1129,4507] (K qqj (K qqh (K qqx (K qqv (K qqw (K qqb (K qqe (K qqd (K qqy (K qqk (K qqo (K qst (K qf9 (K q7e (K qeb (K qn6 (K qpX (K qaL (K qeZ (K qaE (K q5o (K qaD (K qpa (K qpF (K qa6 (K qb4 (K q47 (K q3Q (K qn5 (K q5D (K qt0 (K qee (K qq1 (K qnT (K qaI .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qnJ := g4 4 12 7 9 10 11 (by decide)
abbrev qtf := R [4540,1129,4507] (K qqj (K qqb (K qqc (K qqh (K qqe (K qst (K qf9 (K q7e (K qaE (K q4X (K qte (K qtd (K q1B (K qsX (K q8J (K q7g (K qdc (K qnJ .nil)))))))))))))))))) (by decide +kernel)
abbrev q5l := (pk 8 13 14 15 (by decide)).2.2.1
abbrev q3H := (pk 4 8 12 13 (by decide)).2.2.1
abbrev q5P := g1 0 1 2 8 9 (by decide)
abbrev qjl := g4 2 12 7 4 5 11 (by decide)
abbrev qtg := R [1129,3865,4507] (K qqj (K qqi (K qqv (K qqd (K qqc (K qry (K qs9 (K qqh (K qqe (K qst (K q4W (K qeM (K qpb (K q4V (K qsW (K qeu (K qav (K q2a (K qf9 (K q7e (K qs5 (K qd2 (K qtf (K q5g (K q5l (K qef (K qcQ (K qep (K q4Y (K qpQ (K qcC (K qt0 (K q3H (K q5P (K q0L (K q6k (K q7w (K qco (K qbv (K q3S (K q3R (K qnV (K qjl (K qjt (K q8A (K q7g (K q75 (K qnR (K qt7 (K qsU (K qq5 .nil))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qmh := g4 3 12 7 4 5 11 (by decide)
abbrev qbX := g2 0 2 3 8 12 13 (by decide)
abbrev q1n := (pk 2 3 7 12 (by decide)).2.2.2.2.2.2.1
abbrev qfx := g3 0 7 2 3 5 6 (by decide)
abbrev qth := R [3865,4507] (K qqx (K qqj (K qry (K qqi (K qqe (K qqf (K qs9 (K qqd (K qqv (K qqc (K qsW (K qeu (K qav (K qst (K qeH (K q70 (K q1o (K qdz (K q4W (K qeM (K qpb (K qtg (K q6J (K q5F (K qml (K qmh (K qlj (K qlc (K qbX (K q1n (K q3T (K q6F (K qbu (K qfx (K qh3 (K qds (K q7Y (K ql9 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q2T := (pk 3 8 12 13 (by decide)).2.2.1
abbrev qti := R [1675,4507] (K qqf (K qqx (K qqi (K qqb (K qs9 (K qqd (K qry (K qqe (K qqj (K qst (K qth (K qpa (K qsW (K qeu (K qav (K qeH (K q70 (K qdz (K qml (K qlj (K q2T (K qa6 (K qdC (K qpX .nil)))))))))))))))))))))))) (by decide +kernel)
abbrev qop := g4 4 13 8 9 10 11 (by decide)
abbrev q4p := (pk 6 7 8 12 (by decide)).2.2.2.1
abbrev qaG := g1 6 7 9 10 13 (by decide)
abbrev qmu := g3 3 13 4 8 7 12 (by decide)
abbrev qi7 := g4 1 13 2 3 7 12 (by decide)
abbrev qtj := R [1785,2772,4507] (K qqo (K qqd (K qqj (K qqe (K qqg (K qqh (K qry (K qqi (K qs9 (K qqf (K qqb (K qqv (K qst (K qth (K qpa (K q8c (K qs5 (K qti (K q6J (K qsW (K qeu (K qav (K qb3 (K qf9 (K q7e (K qtf (K qef (K qop (K q7g (K qb9 (K q3H (K qnM (K q3W (K q4p (K qaR (K qny (K qa6 (K qq5 (K qpF (K qaG (K qfh (K qa9 (K q90 (K q2a (K qcr (K q0e (K q6G (K qfA (K qeH (K q70 (K qdC (K qf6 (K qpd (K qnw (K qir (K q8G (K qff (K qac (K qsE (K qnB (K qis (K qh0 (K qcQ (K q5P (K q2c (K qbF (K qmu (K qi7 (K qfS (K qft .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q1Y := (pk 2 7 8 12 (by decide)).2.2.2.2.2.1
abbrev qbe := g1 7 11 12 13 14 (by decide)
abbrev qg1 := g3 0 9 2 8 4 7 (by decide)
abbrev q2Q := (pk 3 7 11 12 (by decide)).2.2.1
abbrev q3K := (pk 4 9 12 13 (by decide)).2.2.1
abbrev qfO := g4 0 7 4 1 3 6 (by decide)
abbrev qtk := R [2772,4507] (K qqg (K qqf (K qqh (K qqd (K qqi (K qqj (K qqe (K qqb (K qs9 (K qqv (K qqo (K qry (K qqt (K qst (K qth (K qpa (K qsW (K qeu (K qb9 (K qf9 (K q7e (K qti (K q6J (K qtf (K qef (K q3H (K qnM (K q3W (K qb3 (K qop (K q7g (K q2a (K qcr (K q0e (K q1Y (K qcQ (K q0G (K qs5 (K q5P (K qav (K qny (K qf6 (K qeH (K q70 (K qdC (K qpF (K qaG (K qfh (K q4p (K qaR (K qbe (K qa6 (K q6G (K q8c (K q90 (K qa9 (K qff (K qq5 (K qfA (K qh2 (K qac (K qpd (K qnw (K qir (K q8G (K qsE (K qnB (K qis (K qg1 (K qfD (K qh0 (K qfZ (K qtj (K q2Q (K qsG (K qaK (K qej (K q3K (K qmw (K qm1 (K q7R (K q5V (K qfO .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q5n := (pk 9 10 11 12 (by decide)).2.2.1
abbrev q31 := (pk 4 5 7 8 (by decide)).1
abbrev qf1 := g2 4 5 8 13 14 15 (by decide)
abbrev qp2 := g4 5 13 8 9 10 11 (by decide)
abbrev qol := g4 4 13 8 5 6 10 (by decide)
abbrev q2L := (pk 3 6 9 10 (by decide)).2.2.2.1
abbrev qon := g4 4 13 8 7 10 11 (by decide)
abbrev qtl := R [4507] (K qqh (K qqx (K qqv (K qqi (K qqb (K qs9 (K qqg (K qqo (K qqj (K qqf (K qry (K qqw (K qqe (K qqd (K qs5 (K qst (K q5n (K qf9 (K q7e (K qeb (K qn6 (K qsW (K q2a (K qeu (K qav (K qb9 (K qth (K qpa (K qpF (K qp8 (K qny (K qb3 (K qaG (K q31 (K qfh (K qaO (K qti (K q6J (K qtf (K qef (K qf1 (K qcQ (K qcr (K q3H (K qom (K qop (K qp2 (K qnM (K qtk (K q3Q (K qn5 (K qol (K qiu (K qhg (K qis (K q9k (K q67 (K q2L (K qsM (K qlf (K qld (K qfZ (K qon (K qfC (K q8f .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qtm := R [3864] (K qtl (K qqb (K qaC .nil))) (by decide +kernel)
abbrev qtn := R [5019] (K qtl (K qql (K q58 .nil))) (by decide +kernel)
abbrev qto := R [5499] (K qtl (K qqj (K qqe (K qpT .nil)))) (by decide +kernel)
abbrev q5y := (pk 10 11 12 13 (by decide)).2.2.2.2.2.2.2
abbrev qtp := R [5531] (K qto (K qqi (K q5y .nil))) (by decide +kernel)
abbrev qtq := R [5565] (K qto (K qqg (K q5A .nil))) (by decide +kernel)
abbrev qtr := R [2390] (K qto (K qqg (K q9Q .nil))) (by decide +kernel)
abbrev qts := R [2902] (K qto (K qqg (K qap .nil))) (by decide +kernel)
abbrev qtt := R [3414] (K qto (K qqg (K qb3 .nil))) (by decide +kernel)
abbrev qbd := g1 7 10 11 13 14 (by decide)
abbrev qtu := R [3926] (K qto (K qqg (K qbd .nil))) (by decide +kernel)
abbrev qeK := g2 4 5 6 7 10 11 (by decide)
abbrev qtv := R [3317] (K qtu (K qqv (K qqd (K qeK .nil)))) (by decide +kernel)
abbrev qeS := g2 4 5 6 10 11 12 (by decide)
abbrev qnj := g4 4 11 7 5 6 10 (by decide)
abbrev q54 := (pk 7 11 12 13 (by decide)).2.2.2.2.2.1
abbrev qf8 := g2 4 7 12 13 14 15 (by decide)
abbrev q3C := (pk 4 7 11 12 (by decide)).2.2.1
abbrev qtw := R [3995,2773] (K qqd (K qtt (K qqi (K qry (K qeS (K qbi (K qnj (K q54 (K qf8 (K q3C .nil)))))))))) (by decide +kernel)
abbrev qcU := g2 1 4 5 6 10 11 (by decide)
abbrev qdM := g2 2 4 5 6 10 11 (by decide)
abbrev q73 := g1 1 2 4 5 8 (by decide)
abbrev qf0 := g2 4 5 8 9 10 11 (by decide)
abbrev q7p := g1 1 2 5 8 9 (by decide)
abbrev qca := g2 0 2 4 8 11 12 (by decide)
abbrev qoD := g4 4 13 12 8 9 10 (by decide)
abbrev qcy := g2 0 4 12 13 14 15 (by decide)
abbrev qja := g4 2 12 4 7 8 11 (by decide)
abbrev qoN := g3 5 11 7 8 6 10 (by decide)
abbrev q46 := (pk 5 7 8 12 (by decide)).2.2.2.2.1
abbrev qj8 := g4 2 12 4 5 7 8 (by decide)
abbrev qgD := g4 0 12 4 2 5 8 (by decide)
abbrev qfB := g3 0 7 2 5 1 3 (by decide)
abbrev qtx := R [4955,73,1265,39,623,2773] (K qqe (K qqd (K qqi (K qqh (K qqj (K qry (K qtt (K qtm (K qcU (K q0x (K qdM (K q73 (K qf0 (K q7p (K qeS (K qbi (K qno (K qpS (K qca (K q7e (K qoD (K qcy (K qek (K qja (K qoN (K q46 (K qj8 (K qgD (K qfB .nil))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qey := g2 3 4 5 6 10 11 (by decide)
abbrev qdb := g2 2 3 4 7 11 12 (by decide)
abbrev q6A := g1 0 3 7 12 13 (by decide)
abbrev q0o := (pk 0 3 4 7 (by decide)).2.2.2.1
abbrev q04 := (pk 0 1 3 4 (by decide)).1
abbrev qbM := g2 0 1 4 7 11 12 (by decide)
abbrev q0C := (pk 1 2 4 7 (by decide)).2.1
abbrev qlL := g4 3 11 7 5 6 10 (by decide)
abbrev q7W := g1 1 3 7 12 13 (by decide)
abbrev q3D := (pk 4 7 11 12 (by decide)).2.2.2.2.1
abbrev qc4 := g2 0 2 4 7 8 13 (by decide)
abbrev qaZ := g1 6 9 10 13 14 (by decide)
abbrev qhv := g3 1 11 2 4 9 10 (by decide)
abbrev qeR := g2 4 5 6 9 10 11 (by decide)
abbrev q1M := (pk 2 4 11 12 (by decide)).2.2.1
abbrev q7I := g1 1 3 5 6 9 (by decide)
abbrev qov := g4 4 13 12 5 7 8 (by decide)
abbrev qty := R [73,3867,39,1784,3961,2773] (K qqi (K qqf (K qtt (K qtq (K qqe (K qqd (K qry (K qqh (K qqw (K qqc (K qnj (K qey (K q6J (K qdb (K qtw (K q6A (K q0o (K q04 (K qbM (K q0C (K q7w (K q2Q (K qlL (K q7W (K q8J (K q3D (K qeS (K qbi (K qc4 (K qtx (K q8r (K qaZ (K qhv (K qeR (K q1M (K q7I (K qek (K qgX (K qov (K q95 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q7L := g1 1 3 5 8 9 (by decide)
abbrev q2D := (pk 3 5 7 8 (by decide)).2.2.2.2.2.2.1
abbrev qdX := g2 2 4 7 8 11 12 (by decide)
abbrev qtz := R [72,39,1708,1776,623,2289,2773] (K qqh (K qqe (K qqd (K qtt (K qtq (K qqi (K qqj (K qdM (K q73 (K qf0 (K qfk (K qfy (K q7L (K q7I (K q2D (K qeR (K qoN (K qaZ (K qdX (K qpS .nil)))))))))))))))))))) (by decide +kernel)
abbrev q2M := (pk 3 7 8 12 (by decide)).2.2.1
abbrev qeL := g2 4 5 6 7 11 12 (by decide)
abbrev qlC := g3 3 11 7 8 9 10 (by decide)
abbrev qtA := R [39,1784,3961,2773] (K qqv (K qqg (K qtm (K qqd (K qtt (K qqf (K qqh (K qqc (K qtq (K qqe (K qey (K q6J (K qnj (K qdb (K qtw (K q6A (K q0o (K q2Q (K qlL (K q2M (K q7W (K q8J (K qeL (K qaQ (K q04 (K qbM (K q0C (K q7w (K qtz (K qtx (K qty (K q9m (K q4S (K qlC .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q3p := (pk 4 6 9 11 (by decide)).2.2.2.2.2.1
abbrev qgk := g4 0 12 1 2 7 8 (by decide)
abbrev qtB := R [3382,1746,3387,2258,6589] (K qts (K qqh (K qqc (K qs9 (K qqu (K qtm (K qry (K qn8 (K q3p (K q8F (K qlw (K q75 (K q7z (K q6m (K q3d (K qio (K qiF (K qh1 (K qfK (K qgk (K qbp (K qbR (K qfl (K qia .nil)))))))))))))))))))))))) (by decide +kernel)
abbrev qn9 := g3 4 11 7 8 5 9 (by decide)
abbrev qcH := g2 1 2 7 8 10 11 (by decide)
abbrev qn3 := g3 4 10 7 8 5 9 (by decide)
abbrev qaj := g1 5 9 10 13 14 (by decide)
abbrev qtC := R [2227,1677,1265,2871,38,1776] (K qqt (K qqc (K qqu (K qqx (K qqi (K qqj (K qtq (K q2k (K q2o (K ql9 (K qn9 (K q5Q (K qh1 (K qcH (K qcI (K qn3 (K qpS (K qaj .nil)))))))))))))))))) (by decide +kernel)
abbrev q1V := (pk 2 7 8 12 (by decide)).1
abbrev qaW := g1 6 8 11 12 13 (by decide)
abbrev qaX := g1 6 8 11 13 14 (by decide)
abbrev qci := g2 0 2 7 8 11 12 (by decide)
abbrev qdq := g2 2 3 7 8 11 12 (by decide)
abbrev qkR := g4 2 13 12 7 8 11 (by decide)
abbrev q6z := g1 0 3 7 8 9 (by decide)
abbrev qgu := g4 0 12 2 3 4 7 (by decide)
abbrev qgy := g4 0 12 2 3 7 11 (by decide)
abbrev qlM := g4 3 11 7 5 9 10 (by decide)
abbrev q5T := g1 0 1 3 5 9 (by decide)
abbrev qtD := R [3350,3516,2869,1135,1167,105,617,3961,6589,3863,590,1265] (K qtm (K qqi (K qqg (K qqc (K qry (K qqd (K qqe (K qqv (K q1X (K q1V (K qeq (K qaW (K qaX (K qci (K qdX (K qdq (K qkR (K q8J (K q6z (K qcs (K qfF (K qgu (K qgy (K qo5 (K qlM (K q94 (K q5T (K qh2 .nil)))))))))))))))))))))))))))) (by decide +kernel)
abbrev q1U := (pk 2 7 8 11 (by decide)).2.2.1
abbrev qke := g3 2 13 11 12 7 11 (by decide)
abbrev q53 := (pk 7 11 12 13 (by decide)).2.2.2.1
abbrev q9f := g1 3 6 8 13 14 (by decide)
abbrev q4w := (pk 6 8 13 14 (by decide)).2.2.2.2.2.1
abbrev qdK := g2 2 4 5 6 8 11 (by decide)
abbrev qc1 := g2 0 2 4 6 8 11 (by decide)
abbrev qnh := g4 4 11 7 5 6 8 (by decide)
abbrev qoh := g3 4 13 11 12 7 11 (by decide)
abbrev qkL := g4 2 13 12 4 7 11 (by decide)
abbrev qgm := g4 0 12 2 1 2 11 (by decide)
abbrev qgw := g4 0 12 2 3 4 11 (by decide)
abbrev qhC := g4 1 11 2 3 6 8 (by decide)
abbrev qlF := g4 3 11 4 5 6 8 (by decide)
abbrev q5W := g1 0 1 3 6 9 (by decide)
abbrev qtE := R [3354,2869,1135,1167,105,1746,617,1165,2770,3963,6589,3863,590,2257,1265] (K qqd (K qqh (K qqi (K qry (K q4S (K qep (K q1U (K qke (K q53 (K q9Y (K q9f (K q4w (K qtD (K qdK (K qc1 (K qnh (K q5K (K qoh (K qkL (K qcs (K qgm (K qgw (K qhC (K qlF (K q5W (K q7I (K qfk .nil))))))))))))))))))))))))))) (by decide +kernel)
abbrev q1P := (pk 2 6 7 8 (by decide)).1
abbrev q1R := (pk 2 6 8 12 (by decide)).1
abbrev q1w := (pk 2 4 6 12 (by decide)).1
abbrev qo7 := g3 4 13 7 12 6 8 (by decide)
abbrev qof := g3 4 13 11 12 6 8 (by decide)
abbrev qos := g4 4 13 12 5 6 8 (by decide)
abbrev qkF := g4 2 13 12 4 6 8 (by decide)
abbrev q8Y := g1 3 5 6 8 9 (by decide)
abbrev qlH := g4 3 11 4 5 9 10 (by decide)
abbrev qgz := g4 0 12 2 4 7 8 (by decide)
abbrev q7P := g1 1 3 6 8 9 (by decide)
abbrev qmx := g3 3 13 4 12 6 8 (by decide)
abbrev qtF := R [2869,1135,1167,105,1746,617,1165,2770,3963,6589,3863,590,2257,1265] (K qqs (K qqi (K qqd (K qry (K qqv (K qqc (K qqe (K qtm (K qqt (K qqp (K q1X (K q1P (K q1R (K q1w (K qek (K q1V (K qeq (K qtE (K qo7 (K qof (K qos (K qkF (K q8Y (K qcs (K qh2 (K qgu (K qgw (K q8J (K qlH (K qgz (K q5T (K qfO (K qgn (K q7P (K qmx .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q6K := g1 1 2 3 4 6 (by decide)
abbrev q8D := g1 3 4 6 8 9 (by decide)
abbrev q3i := (pk 4 6 7 9 (by decide)).2.2.2.2.2.2.2
abbrev q77 := g1 1 2 4 6 9 (by decide)
abbrev q7B := g1 1 3 4 6 9 (by decide)
abbrev q2m := (pk 3 4 6 9 (by decide)).2.2.2.2.2.1
abbrev q6o := g1 0 3 4 6 9 (by decide)
abbrev qdU := g2 2 4 6 8 11 12 (by decide)
abbrev q3j := (pk 4 6 7 12 (by decide)).2.2.2.2.1
abbrev qtG := R [2258,3963,6589,3863,590,1676,1265] (K qqp (K qqf (K qtm (K qqo (K qqd (K qqh (K qtq (K qqi (K qqj (K qqu (K qqg (K qqc (K qry (K q1X (K q1V (K qeq (K q6K (K q8D (K q3i (K q2Y (K q77 (K q8E (K q7B (K q2m (K q6o (K q7b (K q17 (K qtF (K qaj (K qpS (K qpg (K qdU (K qdX (K q3j (K qaX (K q8J (K qkR (K qgu (K qcs .nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q1D := (pk 2 4 7 12 (by decide)).1
abbrev qoz := g4 4 13 12 6 9 10 (by decide)
abbrev qo8 := g3 4 13 7 12 6 9 (by decide)
abbrev q2t := (pk 3 4 7 12 (by decide)).2.2.2.2.1
abbrev qgo := g4 0 12 2 1 3 7 (by decide)
abbrev qhO := g4 1 12 2 3 4 7 (by decide)
abbrev qtH := R [4955,1167,2259,5052,6589,3863,1676,1265] (K qqf (K qtm (K qqi (K qqd (K qqc (K qqg (K qqj (K qry (K q1X (K q1V (K q1D (K qek (K q6K (K q17 (K qeq (K qpS (K qoz (K qdX (K qdq (K q8J (K qn1 (K q7S (K qa4 (K qa0 (K qo8 (K qpU (K q2t (K qkR (K qcs (K qcR (K qgo (K qhO (K q5R .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qhQ := g4 1 12 2 3 5 7 (by decide)
abbrev qoX := g3 5 13 7 12 6 8 (by decide)
abbrev qtI := R [38,1714,1746,3351,598,600,1164,1711,4540,3994] (K qqh (K qqp (K q5W (K q5T (K qhC (K qgT (K qhQ (K q9f (K q8Y (K qoX .nil)))))))))) (by decide +kernel)
abbrev q2W := (pk 4 5 6 9 (by decide)).1
abbrev q1l := (pk 2 3 7 12 (by decide)).1
abbrev qbc := g1 7 9 10 13 14 (by decide)
abbrev qnk := g4 4 11 7 5 9 10 (by decide)
abbrev qdR := g2 2 4 5 9 10 11 (by decide)
abbrev qdV := g2 2 4 6 9 10 11 (by decide)
abbrev qe3 := g2 2 4 7 9 10 11 (by decide)
abbrev qmW := g4 3 13 12 4 7 11 (by decide)
abbrev qc7 := g2 0 2 4 7 11 13 (by decide)
abbrev q6p := g1 0 3 4 7 9 (by decide)
abbrev qdY := g2 2 4 7 8 11 13 (by decide)
abbrev qlI := g4 3 11 4 6 9 10 (by decide)
abbrev qtJ := R [1167,2259,3963,6589,3863,1676,1265] (K qqf (K qtm (K qqm (K qqw (K qtq (K qqd (K qqi (K qqh (K qqc (K qry (K qqg (K qqe (K qqt (K qqp (K q2W (K q4S (K qep (K q5a (K q1U (K qke (K q1X (K q1V (K qeq (K q6K (K q17 (K q1D (K q1l (K qek (K qdE (K qov (K q95 (K qtH (K qaj (K qaZ (K qbc (K qnk (K qdR (K qeR (K qdV (K qe3 (K qmW (K qoh (K qc7 (K qkL (K q5K (K q8J (K q7E (K q6p (K qcs (K qcR (K qdY (K q0l (K qgm (K qgw (K qaX (K qlI (K qlH (K qtI (K qgn (K qfk (K qfH (K q7I (K q7P (K qlF (K qmx (K q9Y .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qgh := g4 0 11 2 1 5 7 (by decide)
abbrev qaf := g1 5 7 11 13 14 (by decide)
abbrev qtK := R [43,687,72,3863,86,1676,2259,6589,1265] (K qqg (K qfz (K qgh (K qtJ (K qaf .nil))))) (by decide +kernel)
abbrev qhD := g4 1 11 2 5 6 7 (by decide)
abbrev qtL := R [685,3863,598,1676,2259,6589,1265] (K qqh (K qqv (K qqg (K qgZ (K qhD (K qtJ (K qaQ .nil))))))) (by decide +kernel)
abbrev q3b := (pk 4 5 9 10 (by decide)).2.2.2.2.1
abbrev q3n := (pk 4 6 9 10 (by decide)).1
abbrev qeB := g2 3 4 5 9 10 11 (by decide)
abbrev qd7 := g2 2 3 4 6 10 11 (by decide)
abbrev q2d := (pk 2 11 12 13 (by decide)).2.2.2.2.2.1
abbrev qbb := g1 7 8 11 13 14 (by decide)
abbrev q89 := g1 1 5 6 8 9 (by decide)
abbrev q5e := (pk 8 11 13 14 (by decide)).2.2.2.2.2.1
abbrev q0n := (pk 0 2 11 12 (by decide)).2.2.1
abbrev qcV := g2 1 4 5 9 10 11 (by decide)
abbrev q7j := g1 1 2 5 6 9 (by decide)
abbrev q65 := g1 0 1 5 6 9 (by decide)
abbrev qiI := g4 2 11 4 5 6 8 (by decide)
abbrev q1L := (pk 2 4 11 12 (by decide)).1
abbrev q0f := (pk 0 2 4 11 (by decide)).2.2.1
abbrev q8d := g1 1 5 7 8 9 (by decide)
abbrev qtM := R [2770,4474,1435,2869,2259,6589,1265] (K qqb (K qqg (K qqh (K qqi (K qqe (K qqf (K qqd (K qtt (K qqp (K qry (K qqw (K qqc (K q2W (K q3b (K q3n (K qeB (K q6J (K qd7 (K q2d (K qdR (K q5K (K qcs (K qgm (K qbb (K qtL (K q89 (K q5e (K qaE (K qaX (K q0n (K qcV (K q0x (K q7j (K q65 (K qiI (K q1L (K q0f (K qek (K qtK (K qov (K q8d .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qeP := g2 4 5 6 8 11 12 (by decide)
abbrev qtN := R [4474,1435,2869,2259,6589,1265] (K qqf (K qtt (K qry (K qqh (K qqg (K qqp (K qqi (K qqj (K qtq (K qqe (K qqd (K q2d (K q2W (K qdR (K q5K (K qcs (K qgm (K q3b (K q3n (K qeB (K q6J (K qd7 (K qaX (K qbb (K qtL (K q89 (K qeP (K qpS (K qtM (K qaZ (K qeR .nil))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q5c := (pk 8 11 12 13 (by decide)).2.2.2.1
abbrev q4R := (pk 7 8 11 12 (by decide)).2.2.2.2.2.2.1
abbrev q1A := (pk 2 4 7 8 (by decide)).2.2.2.2.2.1
abbrev qoA := g4 4 13 12 7 8 11 (by decide)
abbrev qtO := R [3863,1676,4475,2259,6589,1265] (K qqi (K qtm (K qqv (K qqd (K qqg (K qry (K q5c (K q4R (K qeL (K qaQ (K qja (K qtJ (K qek (K q1A (K qoA .nil))))))))))))))) (by decide +kernel)
abbrev qeV := g2 4 5 7 8 12 15 (by decide)
abbrev qow := g4 4 13 12 5 7 9 (by decide)
abbrev qtP := R [686,3892,2458] (K qqc (K qtm (K qqw (K qry (K qqm (K qqo (K q8d (K q8e (K qeV (K qow (K qq0 (K qaK .nil)))))))))))) (by decide +kernel)
abbrev q0g := (pk 0 2 4 12 (by decide)).2.2.1
abbrev qhX := g4 1 12 2 5 7 8 (by decide)
abbrev qtQ := R [1435,687,1166,1177,3862,6589] (K qqv (K qqh (K qry (K qtm (K qtt (K qgZ (K qcs (K qcR (K q0g (K qhX (K qfz (K qoN (K q66 .nil))))))))))))) (by decide +kernel)
abbrev q7i := g1 1 2 4 12 13 (by decide)
abbrev qoB := g4 4 13 12 7 9 10 (by decide)
abbrev qkU := g4 2 13 12 8 9 10 (by decide)
abbrev qkM := g4 2 13 12 4 8 11 (by decide)
abbrev qbN := g2 0 1 5 7 8 12 (by decide)
abbrev qoC := g4 4 13 12 7 9 11 (by decide)
abbrev qcd := g2 0 2 4 8 12 15 (by decide)
abbrev qbS := g2 0 2 3 4 8 12 (by decide)
abbrev qkC := g4 2 13 12 3 7 9 (by decide)
abbrev qtR := R [1166,2458,3862,1129,4475,6589,1265] (K qqb (K qqe (K qtq (K qqv (K qqj (K qtt (K qqd (K qqg (K qtm (K qqc (K qry (K qqm (K qqh (K qqo (K qqf (K qts (K qp7 (K qaZ (K qoD (K q7e (K q7i (K q1A (K q7b (K qgZ (K q3v (K qoB (K q8a (K qtP (K qtQ (K qkU (K qkM (K qno (K qnn (K q66 (K qb1 (K qfz (K qbN (K qoC (K qcd (K q95 (K qq0 (K qgX (K qaK (K q7J (K qit (K ql8 (K q6R (K qbS (K qlE (K qfw (K qkC .nil))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qc3 := g2 0 2 4 7 8 12 (by decide)
abbrev qc2 := g2 0 2 4 6 9 12 (by decide)
abbrev qbY := g2 0 2 4 5 6 7 (by decide)
abbrev q0w := (pk 1 2 3 7 (by decide)).2.2.2.1
abbrev q3r := (pk 4 7 8 9 (by decide)).2.2.2.2.2.1
abbrev q4T := (pk 7 8 11 13 (by decide)).2.2.1
abbrev qcb := g2 0 2 4 8 11 13 (by decide)
abbrev qnq := g4 4 11 8 6 9 10 (by decide)
abbrev qnp := g4 4 11 8 5 9 10 (by decide)
abbrev qob := g3 4 13 8 12 6 10 (by decide)
abbrev qgF := g4 0 12 7 2 4 8 (by decide)
abbrev qpZ := g4 8 15 12 9 10 14 (by decide)
abbrev qaa := g1 5 6 10 14 15 (by decide)
abbrev qc8 := g2 0 2 4 7 12 15 (by decide)
abbrev qlq := g3 3 11 4 8 5 10 (by decide)
abbrev qkx := g4 2 13 12 3 4 8 (by decide)
abbrev qoE := g3 4 14 8 13 6 10 (by decide)
abbrev qtS := R [4475,2259,1434,6589,1264,73,1167] (K qqv (K qtm (K qtn (K qtt (K qqd (K qqe (K qtq (K qtl (K qqh (K qqj (K qqc (K qqf (K qts (K qry (K qc3 (K qn1 (K qa2 (K qc2 (K q78 (K qbY (K q74 (K q7w (K q0w (K q1i (K ql9 (K q6J (K q3r (K q7e (K q75 (K qna (K q4T (K qcb (K qno (K qnq (K qnp (K qa9 (K q8Z (K qa0 (K qob (K qgT (K qcd (K qgF (K q7M (K qpZ (K qcD (K qim (K qaa (K qo9 (K q6R (K qc8 (K qlq (K qpQ (K qkx (K qoE .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qc9 := g2 0 2 4 8 10 11 (by decide)
abbrev q9K := g1 4 8 10 13 14 (by decide)
abbrev qnl := g4 4 11 7 6 9 10 (by decide)
abbrev qn4 := g3 4 10 7 8 6 9 (by decide)
abbrev qpG := g3 7 13 11 12 8 10 (by decide)
abbrev qtT := R [2259,1434,6589,1264,73,1167] (K qtm (K qqx (K qtq (K qqd (K qqv (K qqh (K qqc (K qqf (K qqg (K qqj (K qqe (K qqi (K qbY (K q74 (K q7w (K q0w (K q1i (K ql9 (K q6J (K qc3 (K q3r (K q7e (K qc9 (K q9K (K qn1 (K q8J (K qtS (K qpU (K qa0 (K qnl (K qn4 (K qdb (K qpG .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qgG := g4 0 12 7 2 4 9 (by decide)
abbrev qoc := g3 4 13 8 12 9 10 (by decide)
abbrev qtU := R [248,4955,2361,1169,73] (K qtl (K qqh (K qgF (K qgG (K qoc (K q7g .nil)))))) (by decide +kernel)
abbrev q8Q := g1 3 4 9 12 13 (by decide)
abbrev qbZ := g2 0 2 4 6 7 11 (by decide)
abbrev qc0 := g2 0 2 4 6 7 12 (by decide)
abbrev qc6 := g2 0 2 4 7 11 12 (by decide)
abbrev q9L := g1 4 8 11 13 14 (by decide)
abbrev qn7 := g3 4 11 6 8 5 10 (by decide)
abbrev qtV := R [2258,6589,1264,73,1167] (K qtm (K qqd (K qqv (K qqf (K qqc (K qtn (K qqh (K qqu (K qqe (K qtq (K qqi (K qqj (K qqg (K qry (K qts (K qbY (K q74 (K q7w (K q0w (K q1i (K ql9 (K q6J (K qil (K q8Q (K qc3 (K q3r (K q7e (K q75 (K q77 (K qbZ (K qc0 (K qaP (K qc6 (K qnk (K qaj (K qpS (K qca (K q9L (K qtU (K qcD (K qpf (K qpg (K qn7 (K q8E (K qig .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q2b := (pk 2 8 12 13 (by decide)).2.2.2.2.2.1
abbrev q0m := (pk 0 2 8 12 (by decide)).2.2.1
abbrev qtW := R [6589,1264,73,1167] (K qtm (K qqc (K qqh (K qtl (K qry (K qc3 (K q3r (K q7e (K q0e (K qtV (K qtT (K q2b (K qcs (K q0m .nil)))))))))))))) (by decide +kernel)
abbrev qf4 := g2 4 6 9 10 11 12 (by decide)
abbrev qtX := R [6588,2770,73] (K qqi (K qtl (K qqj (K qqe (K qqh (K qqu (K qbi (K qpW (K qa0 (K qf4 (K qpb (K q77 (K qc0 .nil))))))))))))) (by decide +kernel)
abbrev qch := g2 0 2 7 8 10 11 (by decide)
abbrev qtY := R [73,1167] (K qqv (K qtm (K qqh (K qqc (K qqd (K qts (K qqx (K qqi (K qqj (K qtq (K qbY (K q0d (K qc3 (K q74 (K q75 (K qn1 (K qna (K qtX (K qtW (K qch (K qci (K qn3 (K qpS (K qaj .nil)))))))))))))))))))))))) (by decide +kernel)
abbrev qev := g2 3 4 5 6 7 12 (by decide)
abbrev qd4 := g2 2 3 4 6 7 12 (by decide)
abbrev qtZ := R [3321,1677] (K qqd (K qqv (K qqu (K qqf (K qev (K qd4 (K q6J .nil))))))) (by decide +kernel)
abbrev q9G := g1 4 6 9 10 14 (by decide)
abbrev qam := g1 5 9 11 13 14 (by decide)
abbrev qdr := g2 2 3 7 8 11 13 (by decide)
abbrev qmL := g3 3 13 7 12 6 9 (by decide)
abbrev qu0 := R [2258,3863,2229,2227,4955,2770,1265,6589] (K qqi (K qtm (K qqd (K qqm (K qts (K qqg (K qqj (K qqf (K qqv (K qry (K qqc (K qqt (K qpS (K q4R (K qeL (K qaQ (K q4S (K qep (K q5a (K qa4 (K qcI (K qci (K q1X (K q1V (K qeq (K qtG (K qn8 (K qtZ (K qrZ (K qph (K q9G (K q8a (K qam (K qpU (K qgW (K qkR (K qdr (K qcs (K q7S (K qtC (K qfH (K qgo (K q7Q (K qmL .nil)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qaH := g1 6 7 9 10 14 (by decide)
abbrev qu1 := R [1676,2259,3863,4955,1265,6589] (K qtm (K qqv (K qqd (K qqi (K qry (K qqg (K qqj (K qqh (K qqo (K qpS (K qja (K qek (K q4R (K qeL (K qaQ (K qtO (K qtJ (K qpU (K q7b (K qaH (K qoB .nil))))))))))))))))))))) (by decide +kernel)
abbrev qj3 := g4 2 12 3 7 8 11 (by decide)
abbrev q3k := (pk 4 6 8 9 (by decide)).2.2.2.1
abbrev qla := g3 3 9 7 8 4 6 (by decide)
abbrev qeC := g2 3 4 6 8 11 12 (by decide)
abbrev qmY := g4 3 13 12 7 8 11 (by decide)
abbrev qu2 := R [2259,3863,4955,1265,6589] (K qqj (K qqi (K qry (K qqp (K qqc (K qqg (K qpS (K qj3 (K qdE (K q3k (K qu1 (K qla (K qeC (K qmY (K qaX .nil))))))))))))))) (by decide +kernel)
abbrev qfM := g4 0 7 2 4 5 6 (by decide)
abbrev qu3 := R [3863,4955,1265,6589] (K qqj (K qqi (K qtm (K qqg (K qqv (K qqd (K qqu (K qpS (K q4R (K qeL (K qaQ (K q1X (K q1V (K qci (K qcI (K qfM (K qh3 (K qu2 (K q2Y (K qtG (K qtZ (K qrZ (K q3S (K q84 (K q6B (K qfI (K qu0 (K q62 .nil)))))))))))))))))))))))))))) (by decide +kernel)
abbrev qgV := g3 1 7 2 3 4 6 (by decide)
abbrev qgs := g4 0 12 2 2 7 8 (by decide)
abbrev qbH := g2 0 1 3 7 8 12 (by decide)
abbrev q0O := (pk 1 3 6 7 (by decide)).1
abbrev q9I := g1 4 6 9 13 14 (by decide)
abbrev qu4 := R [590,2228,2258,3862,1265,6589] (K qqb (K qqe (K qqf (K qqd (K qqv (K qqu (K qs9 (K qtm (K qqm (K qry (K qqr (K qp7 (K q84 (K qgV (K q8E (K qh3 (K qh1 (K q62 (K q7z (K qfI (K q07 (K qly (K qck (K qgs (K qbH (K qbV (K qq0 (K qcs (K q0O (K qfm (K q9I (K q7Q (K qkA .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q5H := g1 0 1 2 3 6 (by decide)
abbrev qd8 := g2 2 3 4 7 8 12 (by decide)
abbrev qu5 := R [591,2227,2258,3862,1265,6589] (K qqt (K qqb (K qqe (K qqf (K qqm (K qry (K qtm (K qqg (K qp7 (K q8E (K qtZ (K q2k (K q1X (K q1V (K qeq (K qbp (K qcK (K qhN (K q5F (K q5H (K qq0 (K qcR (K qd8 (K q9I (K qn9 (K qkA (K qam (K qtB (K qph .nil))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q6D := g1 0 4 6 9 10 (by decide)
abbrev qfr := g3 0 7 1 2 4 6 (by decide)
abbrev qhU := g4 1 12 2 4 7 8 (by decide)
abbrev qlJ := g4 3 11 7 4 5 10 (by decide)
abbrev qkD := g4 2 13 12 3 7 11 (by decide)
abbrev qu6 := R [590,2258,4955,1265,6589] (K qqj (K qqi (K qqv (K qqd (K qqg (K qqt (K qqr (K qqb (K qqe (K qqu (K qtm (K qqf (K qts (K qu3 (K qp7 (K q84 (K qgV (K q0T (K q8E (K q2k (K q6D (K qpS (K q4R (K qeL (K qaQ (K qfr (K qu4 (K qna (K qd8 (K qhU (K q6J (K qbC (K qlJ (K qkD .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qu7 := R [2258,4955,1265,6589] (K qqb (K qqe (K qtm (K qqf (K qqv (K qqd (K qu3 (K qp7 (K q2Y (K q3S (K qu6 (K qbp (K qu5 (K q5F (K q8A (K qd2 .nil)))))))))))))))) (by decide +kernel)
abbrev qu8 := R [591,2259,1265,6589] (K qtm (K qqh (K qqe (K qqj (K qqm (K qry (K qqd (K qbp (K q0G (K qcK (K qhN (K q5K (K q5L (K qcO (K qq0 (K qcR (K qiu (K qa4 (K qkG .nil))))))))))))))))))) (by decide +kernel)
abbrev qfu := g3 0 7 1 4 1 5 (by decide)
abbrev qfv := g3 0 7 1 4 3 5 (by decide)
abbrev q6t := g1 0 3 5 6 10 (by decide)
abbrev qhP := g4 1 12 2 3 4 8 (by decide)
abbrev qu9 := R [40,1678,1711,687,2322,2772,600,2771] (K qqd (K qqc (K qtm (K qqv (K qn1 (K qhU (K q3v (K qfu (K qfv (K q66 (K q6t (K qh0 (K ql8 (K qhP .nil)))))))))))))) (by decide +kernel)
abbrev q1u := (pk 2 4 5 8 (by decide)).1
abbrev qif := g4 2 8 3 4 5 6 (by decide)
abbrev qea := g2 2 4 8 9 10 11 (by decide)
abbrev qhk := g3 1 9 4 8 5 6 (by decide)
abbrev qua := R [1163,78,600,88,2769,2771,1201] (K qqw (K qtt (K qqc (K qtn (K qqe (K qqj (K qqd (K qqf (K qtm (K qn1 (K q3v (K q1u (K qdN (K qdM (K qdL (K qif (K qea (K q8d (K q95 (K q9h (K qdy (K qlc (K q6J (K qd8 (K qu9 (K qgp (K qhj (K qhk (K q66 (K qfC (K qgv (K ql8 (K q2y (K q7J (K q5X (K qfG .nil)))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qub := R [2772,1708,620,72,1162] (K q2y (K q7J (K q5X (K qfk .nil)))) (by decide +kernel)
abbrev qou := g4 4 13 12 5 6 10 (by decide)
abbrev q8n := g1 1 6 10 13 14 (by decide)
abbrev qhA := g3 1 11 5 7 6 10 (by decide)
abbrev quc := R [2773,2806,2458,3862,600] (K qqd (K qtm (K qtq (K qtt (K qoN (K qou (K qhX (K q8n (K qhA .nil))))))))) (by decide +kernel)
abbrev q3u := (pk 4 7 8 12 (by decide)).2.2.1
abbrev q25 := (pk 2 7 12 13 (by decide)).2.2.2.2.2.1
abbrev q3O := (pk 5 6 8 9 (by decide)).2.2.2.1
abbrev q2V := (pk 4 5 6 8 (by decide)).2.2.1
abbrev q34 := (pk 4 5 7 12 (by decide)).1
abbrev qf3 := g2 4 5 12 13 14 15 (by decide)
abbrev q1O := (pk 2 5 12 13 (by decide)).2.2.2.2.2.1
abbrev q0h := (pk 0 2 5 12 (by decide)).2.2.1
abbrev q6h := g1 0 2 5 8 9 (by decide)
abbrev qgr := g4 0 12 2 2 4 8 (by decide)
abbrev qox := g4 4 13 12 5 7 11 (by decide)
abbrev qot := g4 4 13 12 5 6 9 (by decide)
abbrev qud := R [1169,656,1129,1435,2771,6589] (K qqi (K qqv (K qqg (K qtl (K qqp (K qtq (K qqc (K qqj (K qqw (K qqd (K qtm (K qry (K qqm (K qqe (K qn1 (K qd8 (K qeR (K qaZ (K q3u (K qf8 (K q25 (K qcs (K q0l (K q6k (K qu3 (K q3O (K q2V (K qf0 (K q34 (K qf3 (K q1O (K q0h (K q6h (K qcR (K qua (K q2b (K qpS (K q4R (K qeL (K qaQ (K qeP (K qaX (K q3v (K qea (K q1G (K qgr (K qhk (K qek (K qox (K qtR (K qot (K qe0 (K qq0 (K q9i (K qhj (K quc (K q66 (K qub (K ql8 (K ql7 (K qgv (K qe3 (K qfC (K qtP .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q68 := g1 0 1 5 7 10 (by decide)
abbrev q1N := (pk 2 5 7 8 (by decide)).2.2.2.2.1
abbrev q32 := (pk 4 5 7 8 (by decide)).2.2.2.2.1
abbrev qj2 := g4 2 12 3 5 7 8 (by decide)
abbrev qez := g2 3 4 5 7 8 12 (by decide)
abbrev qmd := g4 3 12 4 5 7 8 (by decide)
abbrev qmX := g4 3 13 12 5 7 8 (by decide)
abbrev que := R [686,88,6589,618,1199,2804,1711] (K qqc (K qqw (K qry (K qqf (K qtm (K qqb (K qqt (K qqu (K qqe (K qqg (K q8d (K q68 (K q1N (K q32 (K qj2 (K qj8 (K qez (K qmd (K q08 (K qdE (K qek (K q6J (K qgn (K qmX (K qtP (K qd8 (K q7E (K qaE (K q2k (K q3h (K qe3 (K q5e (K qtO (K qtR .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qfJ := g4 0 7 2 1 5 6 (by decide)
abbrev q09 := (pk 0 1 4 5 (by decide)).2.1
abbrev quf := R [43,1129,1169,2329,3380,78,1435,6589,138] (K qry (K qqv (K qcs (K qfJ (K q09 (K q8a (K qgp (K qud .nil)))))))) (by decide +kernel)
abbrev qhR := g4 1 12 2 3 7 8 (by decide)
abbrev qlA := g3 3 11 7 8 5 10 (by decide)
abbrev qug := R [617,5052,2458,2329,1747,3862,88,618,1709,600] (K qqj (K qqb (K qqe (K qtq (K qqv (K qtm (K qts (K qp7 (K qaZ (K qoD (K qhP (K ql8 (K q6F (K qa4 (K qmy (K qgn (K qft (K q5U (K qhR (K qlA .nil)))))))))))))))))))) (by decide +kernel)
abbrev qh4 := g4 1 7 4 3 5 6 (by decide)
abbrev q0p := (pk 0 3 6 7 (by decide)).1
abbrev qgx := g4 0 12 2 3 7 8 (by decide)
abbrev quh := R [2770,2289,3862,1435,6589] (K qqr (K qqb (K qqe (K qqh (K qry (K qqm (K qqf (K qqv (K qqq (K qqt (K qtm (K qts (K qp7 (K qcR (K qhU (K q0T (K q84 (K q3u (K qf8 (K q25 (K qcs (K qgz (K q3v (K q8Z (K q8a (K qh4 (K qgW (K qgZ (K q1l (K q1D (K qe0 (K qdE (K qek (K qq0 (K qa4 (K qmU (K q6K (K qd8 (K qh0 (K qug (K q6y (K q7Q (K q0p (K qfO (K qgx (K q5U (K qlA .nil))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q0N := (pk 1 2 11 12 (by decide)).2.2.1
abbrev q0M := (pk 1 2 8 12 (by decide)).2.2.1
abbrev q0V := (pk 1 5 6 7 (by decide)).1
abbrev qhE := g4 1 11 2 5 6 10 (by decide)
abbrev qhi := g3 1 9 4 7 5 6 (by decide)
abbrev qh6 := g3 1 8 2 4 5 6 (by decide)
abbrev qet := g2 2 8 9 13 14 15 (by decide)
abbrev qmV := g4 3 13 12 4 7 9 (by decide)
abbrev qui := R [685,2771,1273,654,2329,1435,6589] (K qtl (K qqi (K qqp (K qqr (K qqf (K qqv (K qtt (K qqh (K qtm (K qqm (K qqe (K qqj (K qqc (K qry (K qqo (K q3O (K qcR (K q2d (K q0N (K q2b (K q0M (K qcs (K q0V (K qgW (K qhE (K qhg (K qhi (K qh6 (K qhX (K q1l (K qet (K qea (K q95 (K qdE (K qaK (K qhk (K qmV (K qgp (K qu9 .nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qfP := g4 0 7 4 4 5 6 (by decide)
abbrev q4P := (pk 7 8 11 12 (by decide)).2.2.2.1
abbrev qhV := g4 1 12 2 4 8 11 (by decide)
abbrev quj := R [1169,1129,2289,3862,1435,6589] (K qqb (K qqe (K qqv (K qry (K qtm (K qtt (K qqd (K q3v (K qcR (K qhU (K q3u (K qf8 (K q25 (K quh (K qui (K qcs (K q0l (K qgz (K qfP (K qp7 (K q4P (K quf (K qud (K q66 (K qhV (K qno .nil)))))))))))))))))))))))))) (by decide +kernel)
abbrev qgY := g3 1 7 2 4 3 6 (by decide)
abbrev qlB := g3 3 11 7 8 6 10 (by decide)
abbrev qlb := g3 3 9 7 8 5 6 (by decide)
abbrev quk := R [1776,1176,1166,2771,74,1265,3862] (K qqb (K qqe (K qtq (K qqt (K qtt (K qtm (K qqc (K qqh (K qgY (K qp7 (K qaZ (K q7S (K qlB (K qlb (K q5X (K qfB (K qfy (K qtx (K qj8 (K q7J (K q95 (K qgX .nil)))))))))))))))))))))) (by decide +kernel)
abbrev q3N := (pk 5 6 7 10 (by decide)).2.2.2.2.2.2.2
abbrev q7n := g1 1 2 5 7 10 (by decide)
abbrev qul := R [2772,618,70,1134,684,586,88,6589] (K qqf (K qtv (K q6X (K q3N (K q66 (K q7n (K q2F (K qfw (K que .nil))))))))) (by decide +kernel)
abbrev qh5 := g4 1 7 4 4 5 6 (by decide)
abbrev q7s := g1 1 2 5 12 13 (by decide)
abbrev q4N := (pk 7 8 11 12 (by decide)).2.1
abbrev q3E := (pk 4 7 11 12 (by decide)).2.2.2.2.2.2.1
abbrev qaY := g1 6 9 10 12 13 (by decide)
abbrev q1x := (pk 2 4 7 8 (by decide)).1
abbrev qeD := g2 3 4 8 9 10 11 (by decide)
abbrev qfb := g2 4 8 9 13 14 15 (by decide)
abbrev q6L := g1 1 2 3 4 8 (by decide)
abbrev qeE := g2 3 4 12 13 14 15 (by decide)
abbrev qj9 := g4 2 12 4 5 8 11 (by decide)
abbrev qj4 := g4 2 12 4 3 4 11 (by decide)
abbrev qme := g4 3 12 4 8 9 10 (by decide)
abbrev qhu := g3 1 11 2 4 6 10 (by decide)
abbrev qj6 := g4 2 12 4 3 7 8 (by decide)
abbrev q2N := (pk 3 7 8 12 (by decide)).2.2.2.2.1
abbrev qgq := g4 0 12 2 2 3 8 (by decide)
abbrev qmB := g3 3 13 5 12 7 9 (by decide)
abbrev qlt := g3 3 11 5 8 7 10 (by decide)
abbrev qhH := g3 1 12 2 4 3 5 (by decide)
abbrev qlG := g4 3 11 4 5 6 10 (by decide)
abbrev qoY := g3 5 13 8 12 6 10 (by decide)
abbrev qj5 := g4 2 12 4 3 5 8 (by decide)
abbrev qum := R [1168,2289,3862,1435,6589] (K qqi (K qtp (K qqb (K qqc (K qqw (K qqv (K qqd (K qqe (K qqm (K qqo (K qry (K qqj (K qtm (K qtq (K qtu (K qqh (K qtt (K qtl (K qqf (K q3v (K qcR (K qhU (K q3u (K qf8 (K q25 (K quh (K qui (K qcs (K qh5 (K q0x (K q34 (K qf3 (K q7s (K q0h (K q31 (K qf0 (K q7p (K q0C (K q7w (K q4N (K q3E (K qp7 (K qaZ (K qaY (K q4P (K q2d (K q7e (K q1x (K qeD (K qfb (K qoD (K q6L (K qaK (K qek (K qeE (K qj9 (K q1L (K qj4 (K quk (K qme (K qhu (K qj6 (K q2N (K q70 (K q8n (K q6W (K q6X (K qgq (K qmB (K qlt (K qhH (K qul (K qlG (K qoY (K q6P (K qj5 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qmZ := g4 3 13 12 8 9 10 (by decide)
abbrev qj1 := g4 2 12 3 4 7 8 (by decide)
abbrev qun := R [2289,3862,1435,6589] (K qtl (K qqb (K qqe (K qtq (K qqf (K qqd (K qqw (K qqj (K qqc (K qry (K qtm (K qp7 (K qaZ (K q2b (K quh (K qum (K q1G (K quj (K q6J (K qlc (K qez (K qmZ (K q8d (K qdE (K qtQ (K qj1 .nil)))))))))))))))))))))))))) (by decide +kernel)
abbrev quo := R [3862,1435,6589] (K qtl (K qqe (K qqb (K qtq (K qqc (K qts (K qqh (K qqf (K qqv (K qqd (K qs9 (K qtm (K qry (K qqm (K qcR (K qcs (K q2b (K qp7 (K qaZ (K qun (K q8J (K qn1 (K qna (K q8Z (K q8a (K q75 (K qgW (K qiH (K q1h (K qhN (K qgs (K qu7 (K q1o (K qh2 (K qtc (K qdE (K q2f (K qly (K qmU (K qdt (K qa4 (K qq0 .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qjf := g4 2 12 7 3 7 8 (by decide)
abbrev ql6 := g4 3 8 7 4 5 6 (by decide)
abbrev qp1 := g3 5 13 11 12 9 10 (by decide)
abbrev q1S := (pk 2 6 12 13 (by decide)).2.2.2.2.2.1
abbrev q0F := (pk 1 2 6 12 (by decide)).2.2.1
abbrev qlu := g3 3 11 6 8 4 5 (by decide)
abbrev qup := R [1675,4955,1435,6589] (K qqj (K qtm (K qqv (K qqc (K qry (K qtl (K qqi (K qqf (K qqd (K qqp (K qs9 (K quo (K qu3 (K q7w (K q0w (K qcs (K q6k (K q0l (K qjf (K q1m (K qpS (K qcR (K qew (K ql9 (K ql6 (K qmh (K qpE (K q9X (K qp1 (K q1S (K q7Y (K q0F (K qgS (K q7t (K qjd (K qjs (K qlu .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qhf := g3 1 9 2 8 4 5 (by decide)
abbrev qhT := g4 1 12 2 4 5 11 (by decide)
abbrev quq := R [651,1674,1298,4955,592,600] (K qs9 (K qqi (K qhf (K qhT (K q8A (K qp1 .nil)))))) (by decide +kernel)
abbrev qur := R [2226,1674,1272,4955] (K qqh (K qs9 (K qqi (K q74 (K q8A (K qjl (K qp1 .nil))))))) (by decide +kernel)
abbrev qhY := g4 1 12 2 7 8 11 (by decide)
abbrev q10 := (pk 1 7 8 9 (by decide)).2.2.2.1
abbrev q0U := (pk 1 4 7 9 (by decide)).2.2.2.2.1
abbrev q3s := (pk 4 7 8 9 (by decide)).2.2.2.2.2.2.2
abbrev qeT := g2 4 5 7 8 11 12 (by decide)
abbrev q44 := (pk 5 7 8 9 (by decide)).2.2.2.2.2.1
abbrev q1T := (pk 2 7 8 9 (by decide)).2.2.2.2.2.1
abbrev qnE := g4 4 12 7 5 8 11 (by decide)
abbrev q2e := (pk 2 12 13 14 (by decide)).2.2.2.2.1
abbrev q0K := (pk 1 2 7 13 (by decide)).2.2.1
abbrev qkf := g4 2 13 7 4 8 11 (by decide)
abbrev q3l := (pk 4 6 8 11 (by decide)).2.2.2.2.1
abbrev q6i := g1 0 2 6 8 9 (by decide)
abbrev q0j := (pk 0 2 6 12 (by decide)).2.2.1
abbrev qus := R [3351,4955,1435,6589] (K qqf (K qtl (K qqw (K qqg (K qqj (K qqi (K qqc (K qqh (K qqp (K qqu (K qry (K quo (K qu3 (K q7w (K q0C (K qcR (K qpS (K qhY (K q10 (K q0U (K q3s (K q7e (K q0D (K qcs (K q6k (K q0l (K q1E (K qeT (K q44 (K q2b (K q0M (K q1T (K qup (K quq (K q7X (K qnE (K qah (K q2e (K q5P (K qbF (K q0K (K qkf (K q6J (K q3l (K qjs (K q8D (K q6i (K qd6 (K q0j (K qpE (K q1S .nil))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qjm := g4 2 12 7 4 6 8 (by decide)
abbrev q3m := (pk 4 6 8 12 (by decide)).2.2.2.2.1
abbrev qjc := g4 2 12 7 3 4 8 (by decide)
abbrev qut := R [2768,2257,2326,2868,1272,1129,1264] (K qqh (K qqp (K qtl (K qqc (K qts (K qqf (K q7w (K q0D (K qtY (K q8Y (K q9X (K qjm (K q3m (K qfq (K q6v (K qjc (K qim (K qlq (K q6R .nil))))))))))))))))))) (by decide +kernel)
abbrev qgt := g4 0 12 2 2 7 11 (by decide)
abbrev qjo := g4 2 12 7 4 7 11 (by decide)
abbrev qiM := g4 2 11 7 4 7 8 (by decide)
abbrev qnD := g4 4 12 7 5 6 8 (by decide)
abbrev qpi := g3 6 13 8 12 9 10 (by decide)
abbrev qih := g4 2 8 7 3 5 6 (by decide)
abbrev qjn := g4 2 12 7 4 6 9 (by decide)
abbrev quu := R [4955,1435,6589] (K qqi (K qqj (K qtm (K qqw (K qry (K qtt (K qqe (K qqc (K qqg (K qtq (K qtn (K qqd (K qqf (K qqh (K qts (K qtl (K quo (K qcR (K q2b (K q0M (K q2e (K qcs (K qpS (K qu3 (K qup (K q4R (K qeT (K qhY (K q1T (K q6k (K q7w (K q6J (K quq (K q44 (K q10 (K q5P (K q0l (K qgt (K q0C (K q0D (K q7X (K q0U (K qbF (K q1E (K qjo (K qur (K qiM (K qnE (K q3s (K q0K (K qnj (K qio (K qnk (K qn1 (K qah (K q7e (K qkf (K qa9 (K q75 (K qa2 (K qus (K qn7 (K qig (K qut (K qnD (K qpi (K q8Z (K q8E (K qih (K qjn (K q6R (K q78 (K qlq (K qob (K qjc .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q3P := (pk 5 6 8 9 (by decide)).2.2.2.2.2.2.2
abbrev qhs := g3 1 11 2 3 9 10 (by decide)
abbrev q1q := (pk 2 3 11 12 (by decide)).1
abbrev q23 := (pk 2 7 11 12 (by decide)).2.2.2.2.2.2.2
abbrev q1F := (pk 2 4 7 12 (by decide)).2.2.2.2.2.2.1
abbrev q22 := (pk 2 7 11 12 (by decide)).2.2.1
abbrev qiL := g4 2 11 7 4 5 8 (by decide)
abbrev qag := g1 5 8 11 12 13 (by decide)
abbrev quv := R [1272,1435,6589] (K qtl (K qtq (K qqf (K qqh (K qqv (K qqd (K qry (K qqe (K qqi (K qqp (K quu (K qaZ (K qeR (K q3P (K q2d (K q8r (K qhv (K q1L (K qhs (K q1q (K qaj (K q9M (K qcR (K q2b (K q23 (K q1n (K q1F (K q22 (K q1V (K q2Q (K q3C (K qlK (K qnk (K q6M (K q74 (K qd2 (K qdJ (K qii (K q8z (K qpE (K qoL (K qiL (K q1S (K qag (K q0F (K qjs (K q7t .nil))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q6l := g1 0 3 4 5 9 (by decide)
abbrev qdF := g2 2 4 5 6 7 11 (by decide)
abbrev quw := R [2226,1674,1435,6589] (K qry (K qqc (K qqh (K qqd (K qqv (K qqu (K qqg (K qcR (K quv (K q0J (K q7w (K qcs (K q0l (K quo (K q2W (K q74 (K q6l (K qdF (K qfK (K qaQ (K qtG .nil))))))))))))))))))))) (by decide +kernel)
abbrev qoy := g4 4 13 12 6 8 11 (by decide)
abbrev qux := R [1676,3351,1435,6589] (K qqd (K qtq (K qqe (K qqh (K qqi (K qry (K qqp (K qqb (K qqw (K qqg (K qqc (K qqv (K qcR (K quv (K q0J (K q7w (K q2d (K quu (K q8r (K qhv (K q1L (K qek (K qaZ (K qeR (K qaj (K quo (K qcs (K q0n (K q0N (K q8D (K qoy (K q5e (K qtN (K qaE (K qtG (K qov (K qaf (K qaQ (K q8d (K qgh (K qhD (K q65 .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qd3 := g2 2 3 4 6 7 11 (by decide)
abbrev quy := R [1129,1677,1435,6589] (K qtq (K qqt (K qqv (K qqd (K qqe (K qqu (K qqi (K q2k (K quu (K qaj (K qd2 (K quw (K qnk (K qd3 (K qdb (K qaP .nil)))))))))))))))) (by decide +kernel)
abbrev qex := g2 3 4 5 6 8 11 (by decide)
abbrev q61 := g1 0 1 4 5 9 (by decide)
abbrev qmT := g4 3 13 12 4 6 8 (by decide)
abbrev q83 := g1 1 4 6 8 9 (by decide)
abbrev quz := R [3351,1435,6589] (K qtq (K qqi (K qry (K qqv (K qqf (K qqg (K qqe (K qqd (K qqu (K qqp (K qcR (K quv (K q0J (K qh3 (K qcs (K q0l (K qeq (K q2d (K quu (K q8r (K qhs (K q1q (K qdE (K qaj (K qux (K qtZ (K quy (K qpf (K q6J (K q5e (K qeB (K qex (K q61 (K q9Y (K qfI (K qmT (K q83 .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q6E := g1 0 4 7 8 9 (by decide)
abbrev qgA := g4 0 12 2 4 7 11 (by decide)
abbrev quA := R [1435,6589] (K qtq (K qqf (K qqh (K qry (K qqi (K qqg (K qtm (K qqd (K qqc (K qqe (K q2d (K qcs (K quo (K quu (K q8r (K qaj (K qhs (K qhv (K q1q (K q1L (K qdE (K qek (K quz (K qaW (K qaX (K qoL (K q4R (K qmY (K qoA (K ql6 (K q6E (K quw (K qgA (K qnk .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q3F := (pk 4 7 11 13 (by decide)).2.2.2.2.1
abbrev qid := g4 2 7 4 3 4 6 (by decide)
abbrev qky := g4 2 13 12 3 4 11 (by decide)
abbrev qkO := g4 2 13 12 5 8 11 (by decide)
abbrev q6Q := g1 1 2 3 5 9 (by decide)
abbrev qoO := g3 5 11 7 8 9 10 (by decide)
abbrev quB := R [2227,1129,2869,3350,6589] (K qqg (K qqd (K qqj (K qqh (K qqu (K qqc (K qqb (K qqe (K qry (K qtu (K qtm (K qqf (K qoL (K q2V (K qf0 (K q4n (K qaQ (K qaX (K quA (K qnk (K qcV (K qkL (K q3F (K q0x (K q7b (K q0D (K qid (K qky (K q7p (K q3h (K q7w (K qlH (K qkO (K qtO (K q6Q (K qp7 (K qoO (K qtR (K q3S (K q46 (K qcy (K qek (K qj5 (K qgD (K quk (K qlt (K qj6 (K q6X .nil)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q2X := (pk 4 5 6 9 (by decide)).2.2.1
abbrev quC := R [2226,2769,2869,4475,1434] (K qqh (K qqd (K qqe (K qqb (K q2X (K q74 (K q3S (K qii (K qp7 (K qkR .nil)))))))))) (by decide +kernel)
abbrev quD := R [2869,3350,6589] (K qqg (K qqe (K qqf (K qaX (K quA (K qoL (K quC (K qeB (K quB (K q6J .nil)))))))))) (by decide +kernel)
abbrev qcT := g2 1 3 7 8 11 12 (by decide)
abbrev quE := R [3863,1777,3350,1434] (K qqi (K qqg (K qqc (K qqf (K qaX (K qaW (K qkR (K qcT (K q7w (K q0v .nil)))))))))) (by decide +kernel)
abbrev quF := R [1264,1777] (K qqc (K qqf (K q7w (K q1i (K q0w .nil))))) (by decide +kernel)
abbrev qmS := g4 3 13 12 4 5 10 (by decide)
abbrev qcx := g2 0 3 12 13 14 15 (by decide)
abbrev qgB := g4 0 12 3 2 4 8 (by decide)
abbrev quG := R [1134,3862,1169,1675,6589] (K qtt (K qqw (K qqc (K qqd (K qqf (K qqv (K qqh (K qts (K qtq (K qry (K qtm (K qez (K q8d (K qey (K qic (K qgW (K q75 (K q0X (K q66 (K qna (K q8j (K q3v (K qmS (K qcx (K qdE (K qgB (K qj1 (K qfz .nil)))))))))))))))))))))))))))) (by decide +kernel)
abbrev qj0 := g4 2 12 3 3 7 8 (by decide)
abbrev quH := R [1128,2227,3350,6589] (K qtq (K qqf (K qqc (K qqh (K qtm (K qqe (K qqj (K qqm (K qry (K qqd (K quD (K qaj (K quA (K q6J (K q6K (K q6L (K ql9 (K qeD (K q7e (K quE (K quF (K qu7 (K quG (K q1h (K qdt (K qj0 (K qdy (K qq0 (K qdE (K qlc (K qa4 (K qmU .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qo3 := g3 4 13 7 8 6 9 (by decide)
abbrev quI := R [2770,2294,72,5052,3866,590,2259,3380,1129,1434] (K qqv (K qtm (K qtt (K qts (K qqf (K q8Z (K qa4 (K qh2 (K qkG (K qo3 (K qd8 (K qlo (K qln (K q6U (K q5U (K qkA (K qfo (K q7Q .nil)))))))))))))))))) (by decide +kernel)
abbrev qkB := g4 2 13 12 3 7 8 (by decide)
abbrev qkK := g4 2 13 12 4 7 9 (by decide)
abbrev qni := g4 4 11 7 5 6 9 (by decide)
abbrev q8L := g1 3 4 7 9 11 (by decide)
abbrev qkT := g4 2 13 12 7 9 11 (by decide)
abbrev quJ := R [1135,1777,1129,3350,6589] (K qqj (K qqb (K qqe (K qtq (K qry (K qqm (K qqo (K qtt (K qqc (K qqd (K qtm (K qqg (K quF (K quD (K qaj (K qu7 (K qu8 (K quA (K quE (K qp7 (K qkU (K q4n (K qaQ (K qaX (K qj6 (K qdt (K qkB (K qek (K qq0 (K qtR (K qaK (K qtY (K qkL (K qkK (K qnj (K quI (K qn1 (K qiu (K qni (K qot (K qd8 (K qb1 (K q9i (K q8L (K ql7 (K qkT (K qh9 (K qub .nil)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev quK := R [2773,3419,1686,1176,1713] (K qtt (K qtl (K qqf (K qlG (K qoY (K q6P (K qj5 .nil))))))) (by decide +kernel)
abbrev qai := g1 5 9 10 12 13 (by decide)
abbrev q48 := (pk 5 8 9 10 (by decide)).2.2.2.2.1
abbrev q29 := (pk 2 8 11 12 (by decide)).2.2.2.2.2.2.1
abbrev qlp := g3 3 11 4 7 7 10 (by decide)
abbrev qgC := g4 0 12 4 2 3 8 (by decide)
abbrev quL := R [1777,1129,3350,6589] (K qqi (K qqb (K qqg (K qtp (K qqd (K qqv (K qtu (K qry (K qqj (K qtt (K qqh (K qqf (K qtq (K qtv (K qtm (K qqc (K quD (K qaj (K qai (K q48 (K q4n (K qaQ (K qaX (K qaW (K quA (K q2N (K quE (K quF (K q1X (K qu7 (K q29 (K qu8 (K qh3 (K q0x (K q7p (K qkO (K quJ (K q6X (K qgW (K q17 (K q18 (K qlp (K qlt (K qtR (K q3F (K qcy (K qek (K qeE (K qky (K q1L (K qme (K qhu (K q70 (K q8n (K qgC (K quK (K q3N (K q66 (K q2F (K qfw (K qmd (K q8d .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q3I := (pk 4 8 12 13 (by decide)).2.2.2.2.2.1
abbrev q3M := (pk 4 11 12 13 (by decide)).2.2.2.2.2.1
abbrev qcY := g2 1 4 12 13 14 15 (by decide)
abbrev q38 := (pk 4 5 8 12 (by decide)).1
abbrev q0S := (pk 1 4 5 12 (by decide)).2.2.1
abbrev q1H := (pk 2 4 8 12 (by decide)).2.2.1
abbrev qhI := g3 1 12 2 4 3 7 (by decide)
abbrev qht := g3 1 11 2 4 5 10 (by decide)
abbrev qnI := g4 4 12 7 8 9 10 (by decide)
abbrev qj7 := g4 2 12 4 4 7 8 (by decide)
abbrev quM := R [2459,2772,623,2225,4953,6589] (K qtv (K qtl (K qqi (K qts (K qqj (K qtq (K qtm (K qry (K qqc (K qqf (K qqh (K qqv (K q3N (K q3I (K q3M (K qcY (K qek (K q38 (K q0S (K q1H (K q1M (K qhI (K q0x (K q7e (K qht (K q7n (K q3r (K qnI (K q8j (K qj8 (K qj7 (K qf8 (K qmK (K q95 (K q6R (K qgX (K qie (K q7J .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q7a := g1 1 2 4 7 8 (by decide)
abbrev q1y := (pk 2 4 7 8 (by decide)).2.1
abbrev q3t := (pk 4 7 8 11 (by decide)).2.2.2.2.1
abbrev quN := R [1166,1169,2458,1129,4475,6589] (K qqh (K quA (K qkM (K q7a (K q1y (K q3t (K qtR .nil))))))) (by decide +kernel)
abbrev qkJ := g4 2 13 12 4 7 8 (by decide)
abbrev qkS := g4 2 13 12 7 9 10 (by decide)
abbrev quO := R [2289,2294,1167,2326,2458,2772,1776,1129,4955,6589] (K qqj (K qqh (K qtm (K qqe (K qqb (K qts (K qry (K qqm (K qqf (K qqo (K qqd (K qtY (K qoD (K q7e (K quA (K qkU (K q3t (K q1B (K qd8 (K qe0 (K qkJ (K qp7 (K qlA (K qu7 (K qu8 (K qq0 (K q6R (K qaK (K quI (K qit (K qkK (K qiu (K qot (K q8K (K qub (K q9i (K qkS (K qh9 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev quP := R [3862,2288,1674,2227,4955,6589] (K qqd (K qqe (K qqb (K qts (K qtt (K qqh (K qqc (K qqv (K qry (K qqm (K qtm (K qn1 (K q8J (K quA (K qp7 (K qna (K qnb (K q8Z (K q75 (K q78 (K qio (K qu7 (K qu8 (K qkG (K qh2 (K qa4 (K qtc (K qq0 (K qck .nil))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qdh := g2 2 3 4 8 12 15 (by decide)
abbrev quQ := R [2259,1709,37,3867,1264,2770,2294,72,2326,2772,1129,2868,1434] (K qtq (K qqe (K qqh (K qtl (K qqc (K qqf (K qts (K qqj (K qry (K q7w (K qa9 (K qip (K qnl (K q78 (K qfq (K qa0 (K qob (K q6v (K qim (K q6R (K qlq (K qjc (K qdh (K qkx (K qbv (K qpZ (K qpQ (K qaa (K qoE .nil))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qkH := g4 2 13 12 4 6 10 (by decide)
abbrev q8H := g1 3 4 6 10 14 (by decide)
abbrev qdk := g2 2 3 5 6 7 12 (by decide)
abbrev qpP := g4 7 15 12 8 11 13 (by decide)
abbrev qpq := g3 6 14 8 13 9 10 (by decide)
abbrev qlm := g3 3 11 4 6 5 10 (by decide)
abbrev qak := g1 5 9 10 14 15 (by decide)
abbrev qkI := g4 2 13 12 4 6 11 (by decide)
abbrev qpv := g3 6 15 11 13 10 14 (by decide)
abbrev quR := R [1709,2257,37,3863,2770,2294,72,2326,2772,1129,2868,4475,1434] (K qtq (K qqc (K qqh (K qtl (K qqv (K qry (K qqf (K qts (K qkR (K qig (K q7w (K q4T (K qa9 (K qaj (K quQ (K q77 (K q8E (K qkH (K qkF (K qpi (K q8H (K qjm (K qrZ (K qbv (K qdk (K qpQ (K qpP (K q6R (K qpq (K qlm (K qak (K qkI (K qpv .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q35 := (pk 4 5 8 9 (by decide)).2.2.2.1
abbrev q2x := (pk 3 5 6 9 (by decide)).2.2.2.1
abbrev q98 := g1 3 5 9 10 14 (by decide)
abbrev quS := R [2772,2227,3350,6589] (K qqb (K qqg (K qtp (K qtq (K qqv (K qqj (K qqc (K qts (K qqp (K qqd (K qtl (K qqh (K qry (K quH (K quL (K q7S (K qd2 (K quD (K q48 (K q35 (K qaj (K qai (K q4n (K qaQ (K qaX (K quA (K quM (K qoD (K q7e (K qkM (K quN (K qtY (K qkL (K quO (K qn1 (K quP (K qkR (K q4T (K q7w (K qio (K q75 (K q5K (K qn7 (K quR (K q8Y (K q2x (K q8Z (K qos (K q98 (K qoz (K qpi (K qpq (K q77 (K qjm (K qpQ (K qbv .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev quT := R [2227,3350,6589] (K qqi (K qtm (K qqb (K qqg (K qtq (K qqd (K qqt (K qqc (K qqj (K qry (K qtt (K qqh (K quD (K qaj (K q4n (K qaQ (K qaW (K q4R (K qaX (K quA (K quH (K quL (K q7S (K quS (K qnj (K qno (K qkL (K qkM (K q0D (K qgY (K q7e (K q7w (K qoD (K qu3 (K qek (K qlB (K qhI (K q5X (K qtA .nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev quU := R [3350,6589] (K qqg (K qtq (K qqh (K qqd (K qqv (K qs9 (K qtl (K qqf (K qtr (K qaX (K quD (K qaj (K quT (K q2W (K q74 (K q8A (K q7Y (K qu7 (K qdG (K qii (K qd2 (K qlu (K qgS (K qh3 (K qiH (K q9X (K q6N (K q5F (K q4T (K qjd (K qrN .nil))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q3e := (pk 4 5 9 11 (by decide)).2.2.2.1
abbrev qkE := g4 2 13 12 4 5 11 (by decide)
abbrev q4d := (pk 5 9 11 13 (by decide)).2.2.2.2.1
abbrev q5v := (pk 9 11 13 14 (by decide)).2.2.2.2.2.1
abbrev qkP := g4 2 13 12 6 8 11 (by decide)
abbrev quV := R [4475,1128,2226,6589] (K qqf (K qqe (K qqh (K qqv (K qqd (K qqg (K qtq (K qry (K qqp (K qs9 (K qqi (K quA (K q74 (K qdF (K qaQ (K qic (K qkD (K q6M (K qlK (K q9M (K q1s (K q5F (K qbl (K q6J (K q3e (K qkE (K q4d (K q5v (K q9w (K qdJ (K qpE (K qdG (K quU (K qpf (K qkP (K qeG (K qcD (K q7t (K qmh (K qgE (K qp1 (K qk0 (K q7q .nil))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q9l := g1 3 8 11 13 14 (by decide)
abbrev qjg := g4 2 12 7 3 8 11 (by decide)
abbrev quW := R [1128,2226,6589] (K qqh (K qqv (K qqd (K qqf (K qqe (K qtq (K qqi (K qqg (K qqj (K quA (K q74 (K qdF (K qaQ (K qic (K qkD (K qlO (K q70 (K qdG (K q2W (K q6M (K qlK (K q9M (K qpS (K quV (K q9l (K qpU (K qjg (K q9G (K qrZ .nil))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q7y := g1 1 3 4 5 9 (by decide)
abbrev qib := g4 1 13 12 2 7 11 (by decide)
abbrev qgl := g4 0 12 1 2 7 11 (by decide)
abbrev quX := R [4474,2226,6589] (K qqi (K qqh (K qqd (K qqv (K qqg (K qqp (K qqu (K qry (K quW (K qd2 (K q7y (K q6l (K q2X (K q3P (K q8z (K q74 (K qdF (K qaQ (K qaP (K quU (K qdK (K q2W (K q77 (K quA (K q5e (K qah (K q9Y (K qiL (K qkF (K q8D (K qh1 (K qfK (K qib (K qgl (K qbR .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q2g := (pk 3 4 5 9 (by decide)).2.2.2.1
abbrev qp6 := g3 5 14 11 13 9 10 (by decide)
abbrev qjY := g3 2 13 6 12 4 5 (by decide)
abbrev q8O := g1 3 4 9 10 14 (by decide)
abbrev qiN := g4 2 11 7 4 9 10 (by decide)
abbrev q5M := g1 0 1 2 4 9 (by decide)
abbrev quY := R [2226,6589] (K qs9 (K qqi (K qqv (K qqd (K qqg (K qry (K qqp (K qqe (K qqh (K quU (K quA (K q74 (K qdF (K qdG (K qdJ (K qkE (K qaP (K qpE (K q4k (K quW (K qd2 (K q8A (K q2g (K q8C (K qp6 (K qjY (K q8O (K quX (K qpf (K qkP (K qcD (K qeq (K q7t (K q22 (K qgE (K qiN (K q5M .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q4o := (pk 6 7 8 11 (by decide)).2.2.2.2.2.1
abbrev q4v := (pk 6 8 11 13 (by decide)).2.2.1
abbrev qeQ := g2 4 5 6 8 11 13 (by decide)
abbrev q4U := (pk 7 8 11 13 (by decide)).2.2.2.2.1
abbrev q4s := (pk 6 8 9 13 (by decide)).2.1
abbrev qik := g3 2 9 6 8 4 5 (by decide)
abbrev q0A := (pk 1 2 4 6 (by decide)).2.1
abbrev qcW := g2 1 4 6 8 11 12 (by decide)
abbrev qbm := g2 0 1 2 6 7 12 (by decide)
abbrev qbn := g2 0 1 2 6 7 15 (by decide)
abbrev qij := g3 2 9 6 8 3 4 (by decide)
abbrev qjb := g4 2 12 7 3 4 6 (by decide)
abbrev qjZ := g3 2 13 6 12 4 9 (by decide)
abbrev qo2 := g3 4 13 6 12 9 10 (by decide)
abbrev quZ := R [4475,6589] (K qqb (K qqi (K qqd (K qqv (K qqc (K qqs (K qqf (K qqe (K qqp (K qtq (K qry (K qqh (K quY (K quU (K q4o (K quA (K q5c (K q4v (K qeQ (K qkP (K qkR (K q4U (K q4s (K q89 (K q7t (K qik (K quF (K qgZ (K q0A (K q5K (K ql9 (K qkL (K qcW (K qbm (K qbn (K q6J (K qnk (K q8D (K qpf (K qpE (K qpC (K qij (K qaj (K qcD (K qeq (K q8S (K qgE (K qjb (K qjZ (K qo2 (K q7g .nil))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qpV := g3 8 14 11 13 9 13 (by decide)
abbrev q24 := (pk 2 7 12 13 (by decide)).2.1
abbrev qjq := g4 2 12 7 5 8 11 (by decide)
abbrev q1Q := (pk 2 6 7 13 (by decide)).2.2.2.2.1
abbrev q3B := (pk 4 7 11 12 (by decide)).1
abbrev q55 := (pk 7 11 13 14 (by decide)).2.2.2.2.2.1
abbrev qog := g3 4 13 11 12 6 9 (by decide)
abbrev q4r := (pk 6 7 13 14 (by decide)).2.2.2.2.2.1
abbrev qkb := g3 2 13 11 12 4 6 (by decide)
abbrev qv0 := R [1272,1129,1201,6589] (K qqm (K qtm (K qqc (K qqs (K qqj (K qtq (K qqe (K qqd (K qqg (K qqu (K qqh (K qqi (K quZ (K qpV (K qah (K quY (K quA (K q1W (K q24 (K qjq (K q7w (K q1Q (K qpS (K q0D (K qaj (K qaZ (K q1E (K qnk (K qeR (K qkL (K q3B (K q3C (K qa4 (K q55 (K qaQ (K qog (K q23 (K q4r (K qd3 (K q77 (K qkb (K q8I .nil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qpH := g3 7 13 11 12 9 10 (by decide)
abbrev q4Q := (pk 7 8 11 12 (by decide)).2.2.2.2.1
abbrev q8o := g1 1 7 11 13 14 (by decide)
abbrev q0I := (pk 1 2 7 11 (by decide)).1
abbrev qcX := g2 1 4 7 9 10 11 (by decide)
abbrev q2s := (pk 3 4 7 11 (by decide)).2.2.1
abbrev qaV := g1 6 8 10 13 14 (by decide)
abbrev qdf := g2 2 3 4 8 10 11 (by decide)
abbrev qdT := g2 2 4 6 8 10 11 (by decide)
abbrev qkc := g3 2 13 11 12 4 8 (by decide)
abbrev qoG := g3 4 14 11 13 6 9 (by decide)
abbrev qbB := g2 0 1 2 11 12 15 (by decide)
abbrev qa5 := g1 5 6 9 14 15 (by decide)
abbrev qpY := g3 8 15 11 12 9 14 (by decide)
abbrev qv1 := R [591,3962,2869,1129,37,6589] (K qqb (K qqu (K qqp (K qqv (K qqj (K qqo (K qqd (K qqe (K qqc (K qtq (K qqx (K qqh (K qqi (K qqg (K qqn (K quZ (K qpU (K qaH (K qaQ (K qeL (K qpH (K qaZ (K qeR (K qd3 (K q8D (K quU (K q4o (K q4Q (K q8o (K quY (K qnk (K q5e (K qaE (K quA (K q0C (K q0D (K q0I (K qcX (K qkJ (K q3s (K q8J (K qn3 (K q7e (K q2s (K qpG (K qky (K q9K (K qaV (K qdf (K qdT (K q8N (K q77 (K qkc (K qoG (K qbB (K qa5 (K qpY .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qkd := g3 2 13 11 12 7 8 (by decide)
abbrev qkQ := g4 2 13 12 7 8 10 (by decide)
abbrev q7G := g1 1 3 4 8 9 (by decide)
abbrev qhB := g4 1 11 2 3 4 7 (by decide)
abbrev qv2 := R [1167,3962,2869,1129,37,6589] (K qqu (K qqp (K qqv (K qqo (K qqd (K qqb (K qqi (K qqe (K qqj (K qqc (K qtq (K qqx (K qqh (K qqg (K qqn (K quZ (K q5e (K qaE (K qv1 (K q7w (K qkd (K qpU (K qaH (K qaQ (K qeL (K qpH (K qaZ (K qeR (K qd3 (K q8D (K quU (K q4o (K q4Q (K quY (K qnk (K quA (K q1x (K qkJ (K qea (K q8J (K qn3 (K q2s (K qkQ (K qky (K q9K (K qaV (K qdf (K qdT (K q7G (K q77 (K qhB (K qoG (K qbB (K qa5 (K qpY .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qeY := g2 4 5 7 9 10 11 (by decide)
abbrev q7m := g1 1 2 5 7 9 (by decide)
abbrev qkN := g4 2 13 12 5 7 8 (by decide)
abbrev q8b := g1 1 5 6 9 14 (by decide)
abbrev qv3 := R [3962,2869,1129,1162,6589] (K qqj (K qqo (K qqw (K qqb (K qqc (K qqi (K qtq (K qqe (K qqd (K qqv (K qqh (K qqu (K qqp (K qqg (K quZ (K q5e (K qaE (K quA (K qpU (K qaH (K qeY (K q0y (K q7m (K qkN (K q95 (K q5K (K quU (K qaQ (K qeL (K qpH (K qaZ (K qeR (K qv2 (K q7b (K qgZ (K qgX (K q3h (K q89 (K q8b (K q7I (K qlF (K qoG (K qky .nil))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qv4 := R [2869,1129,1162,6589] (K qqj (K qqo (K qqw (K qqg (K qqb (K qqv (K qqh (K qqc (K qqp (K qtq (K qqe (K qqd (K quZ (K q5e (K qaE (K quA (K qpU (K qaH (K qeY (K q0y (K q7m (K qkN (K q95 (K quY (K quU (K q4o (K qnk (K qv3 (K qkL (K q3F (K q0D (K qgZ (K qgX (K qky (K q7w (K q89 (K qu3 (K qlF (K qaZ (K q7I (K qeR .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev q45 := (pk 5 7 8 9 (by decide)).2.2.2.2.2.2.2
abbrev q8p := g1 1 8 11 13 14 (by decide)
abbrev qhJ := g3 1 12 2 4 8 11 (by decide)
abbrev qv5 := R [1129,1162,6589] (K qqg (K qqo (K qqw (K qqe (K qqc (K qtq (K qqi (K qqj (K qqd (K qry (K qqh (K qqu (K qqp (K quZ (K qpU (K qaH (K qeY (K q45 (K q0y (K q7p (K q8p (K quU (K qv0 (K qv4 (K qaj (K qpS (K qeP (K qhJ (K q3O (K qek (K qa0 (K qoz (K qrZ (K q77 (K qd4 (K qdU (K q8D .nil))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qeA := g2 3 4 5 8 11 12 (by decide)
abbrev qv6 := R [1675,6589] (K qqg (K qqo (K qqw (K qqc (K qqe (K qtq (K qqi (K qqj (K quY (K quZ (K qpU (K qaH (K qeY (K q45 (K q35 (K qah (K qeB (K qeA (K qaj (K qpS .nil)))))))))))))))))))) (by decide +kernel)
abbrev qv7 := R [6589] (K qqb (K qqf (K qqe (K qqc (K qtq (K quU (K q4o (K quY (K qv6 (K q6J (K qv5 (K qdR (K qio (K qaj (K qu3 .nil))))))))))))))) (by decide +kernel)
abbrev qbf := g1 8 11 12 13 14 (by decide)
abbrev qv8 := R [4472] (K qv7 (K qqi (K qbf .nil))) (by decide +kernel)
abbrev qv9 := R [5496] (K qv7 (K qqi (K qbi .nil))) (by decide +kernel)
abbrev qva := R [4957] (K qv7 (K qqj (K qtl (K qpW .nil)))) (by decide +kernel)
abbrev qvb := R [1811] (K qv9 (K qqj (K qqe (K qeH .nil)))) (by decide +kernel)
abbrev qvc := R [2773] (K qv9 (K qqd (K qtt (K qeS .nil)))) (by decide +kernel)
abbrev qvd := R [3892] (K qva (K qqo (K qaH .nil))) (by decide +kernel)
abbrev qf7 := g2 4 7 9 10 11 12 (by decide)
abbrev qve := R [2291] (K qvd (K qqe (K qv9 (K qf7 .nil)))) (by decide +kernel)
abbrev q4c := (pk 5 9 10 14 (by decide)).2.2.2.2.2.1
abbrev qvf := R [2909,2868] (K qva (K q4c .nil)) (by decide +kernel)
abbrev q4q := (pk 6 7 10 14 (by decide)).2.2.2.2.2.1
abbrev qvg := R [3421,3932] (K qtv (K q4q .nil)) (by decide +kernel)
abbrev qvh := R [3421,3380] (K qva (K q4z .nil)) (by decide +kernel)
abbrev qvi := R [36,1162] (K qqh (K q5K .nil)) (by decide +kernel)
abbrev qvj := R [1128,1674] (K qqf (K q6J .nil)) (by decide +kernel)
abbrev qvk := R [1162,2226] (K qqh (K q74 .nil)) (by decide +kernel)
abbrev qvl := R [1164,2258] (K qqh (K q77 .nil)) (by decide +kernel)
abbrev q8g := g1 1 5 9 10 14 (by decide)
abbrev qvm := R [690,2868] (K qva (K q8g .nil)) (by decide +kernel)
abbrev qvn := R [1676,2256] (K qqp (K q8D .nil)) (by decide +kernel)
abbrev q91 := g1 3 5 6 10 14 (by decide)
abbrev qvo := R [3420,1708] (K qvc (K q91 .nil)) (by decide +kernel)
abbrev qvp := R [1714,2868] (K qva (K q98 .nil)) (by decide +kernel)
abbrev qvq := R [3380,2770] (K qva (K qa0 .nil)) (by decide +kernel)
abbrev qvr := R [5598,2868] (K qva (K qak .nil)) (by decide +kernel)
abbrev qvs := R [3350,4474] (K qqg (K qaX .nil)) (by decide +kernel)
abbrev qcu := g2 0 3 5 6 7 12 (by decide)
abbrev qvt := R [107,3321,1709] (K qqv (K qcu .nil)) (by decide +kernel)
abbrev qvu := R [1679,2289,1129] (K qtm (K qd8 .nil)) (by decide +kernel)
abbrev qvv := R [1163,3321] (K qqv (K qqd (K qdG .nil))) (by decide +kernel)
abbrev qvw := R [2257,1165,3351] (K qv8 (K qdU .nil)) (by decide +kernel)
abbrev qdW := g2 2 4 6 10 11 12 (by decide)
abbrev qvx := R [2261,1165] (K qtt (K qv9 (K qdW .nil))) (by decide +kernel)
abbrev qvy := R [3321,3995] (K qqv (K qqd (K qeM .nil))) (by decide +kernel)
abbrev qeN := g2 4 5 6 7 12 15 (by decide)
abbrev qvz := R [3321,3999] (K qqv (K qqd (K qeN .nil))) (by decide +kernel)
abbrev qvA := R [2771,3381] (K qqd (K qqe (K qeR .nil))) (by decide +kernel)
abbrev qf2 := g2 4 5 9 10 11 12 (by decide)
abbrev qvB := R [2869,2227] (K qqe (K qv9 (K qf2 .nil))) (by decide +kernel)
abbrev qvC := R [2259,3381] (K qqe (K qv9 (K qf4 .nil))) (by decide +kernel)
abbrev qhW := g4 1 12 2 5 6 7 (by decide)
abbrev qvD := R [3321,600,685] (K qqv (K qhW .nil)) (by decide +kernel)
abbrev qvE := R [1709,1678,2771] (K qve (K ql7 .nil)) (by decide +kernel)
abbrev qvF := R [2771,1675] (K qqd (K qvb (K qlc .nil))) (by decide +kernel)
abbrev qvG := R [2262,1676,1717] (K qts (K qlm .nil)) (by decide +kernel)
abbrev qvH := R [2771,2288] (K qqd (K qqc (K qn1 .nil))) (by decide +kernel)
abbrev qvI := R [3381,3862] (K qqb (K qqe (K qp7 .nil))) (by decide +kernel)
abbrev qvJ := R [3381,3320] (K qqe (K qv9 (K qpb .nil))) (by decide +kernel)
abbrev q0W := (pk 1 5 6 9 (by decide)).2.2.2.1
abbrev q6x := g1 0 3 5 10 14 (by decide)
abbrev qpL := g3 7 15 12 13 10 14 (by decide)
abbrev qbD := g2 0 1 2 12 13 15 (by decide)
abbrev qvK := R [2770,4475,37,2908,5599,1715,691] (K qvq (K q0W (K q2x (K qvI (K qvJ (K qvC (K qvy (K qvz (K qtZ (K qvt (K qvD (K qvl (K qpP (K q6x (K qvx (K qvG (K q8H (K qvg (K qpv (K qpL (K qkI (K qbD .nil)))))))))))))))))))))) (by decide +kernel)
abbrev qvL := R [2771,1129] (K qvA (K qvH (K qvh (K qvu (K qvo (K qvE .nil)))))) (by decide +kernel)
abbrev qvM := R [2770] (K qvq (K qvJ (K qvC (K qvv (K qtZ (K qvl (K qvk (K qvi (K qvn (K qvB (K qvw (K qvm (K qvp (K qvr (K qvf (K qvs (K qvK .nil))))))))))))))))) (by decide +kernel)
abbrev qvN := R [1675] (K qvM (K qvF .nil)) (by decide +kernel)
abbrev qvO := R [1129] (K qvM (K qvL .nil)) (by decide +kernel)
private theorem impossible : False :=
  R [] (K qvO (K qvN (K qvj .nil))) (by decide +kernel) (by simp [FalseOn])

end CupCertificate
end

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h hp s0 s1 s2 s3 s4 s5 s6
  by_contra no
  letI : Frame h := ⟨hp,no,s0,s1,s2,s3,s4,s5,s6⟩
  exact CupCertificate.impossible
