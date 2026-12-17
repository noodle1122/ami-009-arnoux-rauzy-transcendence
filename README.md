# Transcendence of Arnoux–Rauzy Expansions in Algebraic Bases

AMI research report, v1.0 (2026-12-17)

## Abstract

The argument pairs a simultaneously contracting-place arithmetic synchronization theorem with a finite-window first-crossing and descent argument. The stated proof is presented for scrutiny; no priority, external validation, or full machine verification is claimed.

## Main theorem

For an Arnoux–Rauzy word on an alphabet of at least two numerical symbols, the series sum of w_i beta^(-i), i starting at zero, is transcendental for every algebraic beta with |beta| > 1, including complex bases. The general theorem uses a recurrent nonconstant word with low block complexity and connected extension graphs, including at the empty word.

## Prior work and scope

Seo and Steiner, arXiv:2610.00856v2, Question 1.1 states the Arnoux–Rauzy question and their Theorem 1.3 already covers subclasses with extra hypotheses. Kebis (Oxford MSc thesis, 2023) gives a base-field dichotomy. Berthé et al., arXiv:1308.4260, provides the known tree property. The candidate distinction is the full algebraic-base scope via arithmetic synchronization and connected extension graphs.

## Review and verification

Independent AI written review checked comparison of different contracting places, prefix compression, fixed invertible shifted forms for the Subspace Theorem, and the connected extension-graph descent. Lean verifies only discrete abstract lemmas, not arithmetic synchronization, the AR graph hypotheses, or the full theorem.

[English PDF](paper.pdf) · [LaTeX source](paper.tex) · [Verification](VERIFY.md) · [Review summary](REVIEW.md) · [中文说明](SUMMARY-ZH.md) · [Citation](CITATION.bib)

AI research agents developed the mathematics and carried out independent internal checks; an AI coordinator handled the final technical check and release. Zhang Xun is the human project initiator and maintainer, not a mathematical author. Neither a human nor an AI is listed as a mathematical author. This report has not received external peer review. No priority claim is made.

Report errors or relevant literature via [Issues](https://github.com/noodle1122/ami-009-arnoux-rauzy-transcendence/issues). Public availability does not grant a new reuse licence.

### Primary sources

- [Seo–Steiner, Question 1.1](https://arxiv.org/abs/2610.00856v2)
- [Kebis, University of Oxford thesis](https://ora.ox.ac.uk/objects/uuid%3Aa23ad776-81d2-4fcb-8c63-4923295ab0c5)
- [Berthé et al., Example 3.2](https://arxiv.org/abs/1308.4260)
- [Bilu, Theorem 2.5](https://www.numdam.org/item/AST_2008__317__1_0.pdf)
