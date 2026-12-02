# ================================================================
# ROHIT EXE STORE — OFFICIAL SHOP BOT
# ================================================================
# DEVELOPER / CREATOR : @ROHIT_EXE07
# PROJECT             : ROHIT EXE STORE TELEGRAM SHOP BOT
# ================================================================
# Developed and maintained by @ROHIT_EXE07.
# Features: Telegram Storefront, Product and Plan Management,
# INR / USDT Pricing, Secure Wallet Operations, UPI Payments,
# Payment Status Verification, Automated Digital Key Delivery,
# Reseller Accounts and Reseller Prices, Coupon Management,
# Referral Rewards, Lucky Spin, Gameplay Videos, Product APKs,
# Order History, Support Tickets, AI Support, Admin Controls,
# Ban / Unban Management, Broadcasts, Sales Reports, Backups,
# and Product Sales Rankings.
#
# IMPORTANT: Payment success must be verified by the payment
# provider before crediting wallets or delivering products.
# Protect your bot token and API keys using environment variables.
# Do not remove this developer attribution from redistributed code.
# ================================================================

# Shop Bot Code Make By - @krishBhi001
# Instant Payment | Auto Key Delivery | Verification System | API System


import io
import math as _math
import json
import html
import unicodedata
import base64
import logging
import sqlite3
import re
import asyncio
from telegram.error import RetryAfter, Forbidden, BadRequest, TimedOut, NetworkError
import random
import string
import time
import uuid
import threading
import os
import shutil
from urllib.parse import urlparse
import zipfile
from pathlib import Path
import requests
from urllib.parse import urlencode
from datetime import datetime, timedelta, timezone
try:
    from zoneinfo import ZoneInfo
except ImportError:  # Python < 3.9 fallback
    ZoneInfo = None
from telegram import (
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    InputMediaDocument,
    KeyboardButton,
    ReplyKeyboardMarkup,
    ReplyKeyboardRemove,
    Update
)
from telegram.request import HTTPXRequest
from telegram.ext import (
    ExtBot,
    Application,
    ApplicationHandlerStop,
    CallbackQueryHandler,
    CommandHandler,
    ContextTypes,
    MessageHandler,
    filters
)

# ---------------------------------------------------------
# CONFIGURATION
# ---------------------------------------------------------
def load_bot_token():
    """Read the token from the environment or a private local file."""
    token = os.getenv("BOT_TOKEN", "").strip()
    if not token:
        token_file = Path(__file__).resolve().with_name("bot_token.txt")
        if token_file.is_file():
            token = token_file.read_text(encoding="utf-8").strip()
    return token

BOT_TOKEN = load_bot_token()
ADMIN_ID = int(os.getenv("ADMIN_ID", "8624265339"))
DEFAULT_ADMIN_USERNAME = os.getenv("ADMIN_USERNAME", "@krishBhi001")

# --- GROUP NOTIFICATION SETTINGS ---
GROUP_ID = 0
GROUP_LINK = ""
PURCHASE_GROUP_ID = 0
GROUP_PROOF_PHOTO = ""
BUY_NOW_LINK = ""
PAYMENT_PROOFS_LINK = ""

# ---------------------------------------------------------------
# KPPANEL - the ONLY purchase API of this bot (permanent).
# It cannot be changed or replaced from inside the bot.
#   POST https://api.kppanel.shop/api/v1/generate
#        {"product_id": <Variant ID>, "quantity": n, "idempotency_key": "order-..."}
#   GET  /balance   -> reseller balance
#   GET  /catalog   -> products & prices
# Every plan stores the KPPANEL catalog id in its Variant ID field.
# The key below is the default; the get_store_api_key() environment variable overrides it.
# ---------------------------------------------------------------
API_URL = "https://api.kppanel.shop/api/v1"
DEFAULT_API_KEY = ""

DEFAULT_FAMPAY_UPI = "samiranbhuyan@fam"
DEFAULT_FAMPAY_API_KEY = os.getenv("FAMGATEWAY_API_KEY", "").strip()

OLD_DEFAULT_AI_API_KEY = os.getenv("GEMINI_API_KEY", "")
DEFAULT_AI_API_KEY = os.getenv("GEMINI_API_KEY", "")
AI_MODELS = ["gemini-3.5-flash", "gemini-flash-latest", "gemini-3.5-flash"]
AI_API_BASE = "https://generativelanguage.googleapis.com/v1beta/models"
AI_MAX_HISTORY = 12

DB_PATH = os.getenv("STORE_DB_PATH", "store_bot.db")

# ---------------------------------------------------------------
# CHILD BOT MODE
# The main bot starts every child bot as its own process running THIS same
# file, so a child is a same-to-same copy (same UI, same admin panel).
# A child always has: its own automatically created database, manual keys only
# (no reseller API), no Child Bot Manager, and none of the owner's private
# groups / payment keys / links.
# ---------------------------------------------------------------
IS_CHILD_BOT = bool(os.getenv("STORE_CHILD_BOT"))
MAIN_DB_PATH = os.getenv("MAIN_STORE_DB_PATH", "store_bot.db")
CHILD_BOT_ID = os.getenv("CHILD_BOT_ID", "")
CHILD_BOT_USERNAME = os.getenv("CHILD_BOT_USERNAME", "").lstrip("@")
MAIN_BOT_USERNAME = os.getenv("MAIN_BOT_USERNAME", "").lstrip("@")
if IS_CHILD_BOT:
    GROUP_ID = 0
    GROUP_LINK = ""
    PURCHASE_GROUP_ID = 0
    GROUP_PROOF_PHOTO = ""
    PAYMENT_PROOFS_LINK = ""
    BUY_NOW_LINK = ("https://t.me/%s?start=ref_%s" % (CHILD_BOT_USERNAME, ADMIN_ID)) if CHILD_BOT_USERNAME else "https://t.me/"
    DEFAULT_FAMPAY_UPI = ""
    DEFAULT_FAMPAY_API_KEY = ""
    DEFAULT_ADMIN_USERNAME = os.getenv("ADMIN_USERNAME", "")
    DEFAULT_API_KEY = ""
    DEFAULT_AI_API_KEY = ""
    OLD_DEFAULT_AI_API_KEY = ""

logging.basicConfig(level=logging.INFO)

PROCESSING_PURCHASES = set()
DB_LOCK = threading.RLock()

# Reuse HTTP connections for reseller API calls to reduce TLS/connection overhead.
_API_HTTP_LOCAL = threading.local()
def _get_api_http_session():
    session = getattr(_API_HTTP_LOCAL, "session", None)
    if session is None:
        session = requests.Session()
        adapter = requests.adapters.HTTPAdapter(pool_connections=4, pool_maxsize=8, max_retries=0)
        session.mount("https://", adapter)
        session.mount("http://", adapter)
        _API_HTTP_LOCAL.session = session
    return session

# ============================================================
# BUTTON LABELS
# ============================================================
BTN_TEXT = {
    "btn_shop": "Shop Now",
    "btn_upgrade": "Reseller",
    "btn_reseller_dashboard": "Dashboard",
    "btn_profile": "My Profile",
    "btn_add_bal": "Add Balance",
    "btn_history": "All Orders",
    "btn_refer": "Referral",
    "btn_spin": "Lucky Spin",
    "btn_top_buyers": "Top Buyers",
    "btn_how": "How To Buy",
    "btn_support": "Support",
    "btn_get_files": "Get Files",
    "btn_back": "Back",
}

SHOP_HEADER_TEXT = (
    '<tg-emoji emoji-id="5983399041197675256">🏪</tg-emoji> <b>ALL STORE SHOP BOT</b>\n'
    "━━━━━━━━━━━━━━━━━━━━\n"
    "<i>Pick a product:</i>"
)



def parse_duration_hours(duration_str):
    """Best-effort parse of a plan's duration label into hours, for sorting."""
    if not duration_str:
        return float('inf')
    s = str(duration_str).strip().lower()
    m = re.match(r'(\d+(?:\.\d+)?)\s*(hours?|hrs?|h|days?|d|minutes?|mins?|m)\b', s)
    if not m:
        return float('inf')
    val = float(m.group(1))
    unit = m.group(2)
    if unit.startswith('day') or unit == 'd':
        return val * 24
    if unit.startswith('hour') or unit.startswith('hr') or unit == 'h':
        return val
    if unit.startswith('min') or unit == 'm':
        return val / 60
    return float('inf')


def escape_markdown(text):
    if not text:
        return ""
    return str(text).replace("*", "\\*").replace("_", "\\_").replace("`", "\\`").replace("[", "\\[")


# ============================================================
# MARKDOWNV2 HELPERS
# ============================================================
MDV2_SPECIAL = set(r'_*[]()~`>#+-=|{}.!')


def md_escape(text):
    if text is None:
        return ""
    return "".join("\\" + c if c in MDV2_SPECIAL else c for c in str(text))


def fmt_amount(x):
    try:
        return md_escape(f"{x:.2f}")
    except Exception:
        return md_escape(str(x))


def fmt_inr_tag(x):
    try:
        val = float(x)
    except (TypeError, ValueError):
        return f"{x}₹"
    if val == int(val):
        return f"{int(val)}₹"
    return f"{val:.2f}₹"


MAINTENANCE_MSG = (
    '<tg-emoji emoji-id="5877260593903177342">🛠</tg-emoji> <b>UNDER MAINTENANCE</b> <tg-emoji emoji-id="5877260593903177342">🛠</tg-emoji>\n'
    '━━━━━━━━━━━━━━━━━━━━\n\n'
    'The bot is temporarily offline for maintenance.\n'
    'Please check back shortly — thank you for your patience.'
)

PAYMENT_MAINTENANCE_MSG = (
    "🛠 *Payment System Under Maintenance* 🛠\n"
    "━━━━━━━━━━━━━━━━━━━━\n\n"
    "⏳ Please wait a while or contact the admin\\."
)

BANNED_MSG = (
    '<tg-emoji emoji-id="5774077015388852135">🚫</tg-emoji> <b>YOU ARE BANNED</b> <tg-emoji emoji-id="5774077015388852135">🚫</tg-emoji>\n'
    '━━━━━━━━━━━━━━━━━━━━\n\n'
    '<tg-emoji emoji-id="6037249452824072506">❌</tg-emoji> Your account has been banned by the admin.\n'
    '<tg-emoji emoji-id="5904248647972820334">📞</tg-emoji> Contact support if you think this is a mistake.'
)

def premium_enabled():
    # Independent switch: OFF converts custom emoji to ordinary Unicode emoji.
    try:
        return get_setting('bot_premium', '1') == '1'
    except Exception:
        return True


def button_colors_enabled():
    # Button colours require Bot Premium; disabling Premium removes both
    # custom emoji and Telegram button colours while keeping normal emoji.
    try:
        return premium_enabled() and get_setting('button_colors', '1') == '1'
    except Exception:
        return True


_PREMIUM_TAG = re.compile(r'<tg-emoji\s+emoji-id=["\']\d+["\']\s*>(.*?)</tg-emoji>', re.I | re.S)


def plain_premium_text(value):
    if not isinstance(value, str):
        return value
    return _PREMIUM_TAG.sub(lambda m: m.group(1), value)


# Consistent, meaningful standard emoji for every non-premium button.
_NORMAL_BUTTON_ICONS = {
    'user_shop':'🛒', 'user_profile':'👤', 'user_add_balance':'💰',
    'user_history':'📦', 'user_refer_earn':'🎁', 'user_lucky_spin':'🎰',
    'user_top_buyers':'🏆',
    'user_how_to_use':'📖', 'user_support':'🎧',
    'user_reseller_dashboard':'💎', 'user_upgrade_reseller':'💎',
    'user_reseller_upgrade_now':'💎', 'user_open_ticket':'🎫',
    'user_export_orders':'📄', 'order_redeem_coupon':'🎟️',
}

def normal_button_label(label, callback_data=None, url=None):
    """Meaningful standard emoji per action when Premium is OFF."""
    # Idempotent: StoreBot._post may normalize a button a second time.
    # Remove any previously added emoji before choosing the single correct icon.
    label = _clean_button_label(label).strip()
    # Symbols such as ⏱ (without variation selector) survive the generic cleaner.
    # Never prepend a second icon to an already decorated label.
    label = re.sub(r'^[\s\u2300-\u23ff\u2190-\u21ff\u25a0-\u25ff\u2b00-\u2bff]+', '', label).strip()
    cb = str(callback_data or '').lower()
    low = label.lower()
    icon = _NORMAL_BUTTON_ICONS.get(cb)
    exact = {
        'main_menu': '🏠', 'admin_main_panel': '🏠',
        'user_get_files': '📥', 'user_spin_now': '🎰',
        'deposit_custom': '🪙', 'admin_bot_stats': '📊',
        'admin_broadcast': '📣', 'admin_menu_settings': '⚙️',
        'admin_menu_pricing': '💲', 'admin_menu_reseller': '👑',
        'admin_check_payments': '🧾', 'admin_price_setup': '🏷️',
        'admin_prod_offer': '🎯', 'admin_plan_variant': '🧩',
        'admin_set_prod_apks': '📲', 'admin_switch_provider': '🔀',
        'admin_input_store_api': '🔐', 'admin_input_fampay_key': '🔐',
        'admin_input_paytm_mid': '🏦', 'admin_input_paytm_mkey': '🔐',
        'admin_input_paytm_upi': '📱', 'admin_input_upi': '📱',
        'admin_set_reseller_price': '👑', 'admin_rem_keys': '🗝️',
        'admin_rem_custom_price': '🏷️', 'admin_edit_plan_info': '📝',
        'admin_toggle_payment_maintenance': '🛠️', 'admin_toggle_auto': '🔵', 'admin_toggle_manual': '🟢',
        'admin_toggle_bot_premium': '✨',
        'apklinks_confirm': '📥', 'apklinks_skip_files': '⏭️',
        'apklinks_skip_links': '⏭️', 'apklinks_skip_video': '⏭️',
        'prodoffer_remove': '🗑️', 'prodoffer_tgt_all': '🌍',
        'prodoffer_tgt_custom': '🎯', 'prodoffer_tgt_reseller': '👑',
        'prodoffer_tgt_users': '👥', 'remkeyall_confirm': '⚠️',
        'remkeyall_execute': '🗑️',
    }
    icon = icon or exact.get(cb)
    # Action-specific callbacks win over generic words like "set" or "add".
    if not icon:
        prefixes = (
            ('shop_prod_', '🛒'), ('buy_final_', '⏱️'),
            ('wallet_pay_', '💰'), ('order_pay_upi_', '📲'),
            ('deposit_usdt_', '🪙'), ('ticket_reply_', '💬'),
            ('ticket_view_', '🎫'), ('user_history_page_', '📜'),
            ('admin_ban_', '🚫'), ('admin_unban_', '🕊️'),
            ('admin_del_', '🗑️'), ('admin_add_', '➕'),
            ('admin_edit_', '✏️'), ('admin_backup', '💾'),
            ('admin_restore', '♻️'), ('admin_price_', '💲'),
            ('admin_plan_', '⏳'), ('admin_prod_', '🔑'),
        )
        for prefix, candidate in prefixes:
            if cb.startswith(prefix):
                icon = candidate
                break
    if not icon:
        rules = (
            (('back', 'previous', 'return'), '🔙'),
            (('next', 'continue'), '➡️'),
            (('cancel', 'close', 'reject'), '❌'),
            (('delete', 'remove', 'clear', 'wipe'), '🗑️'),
            (('maintenance',), '🛠️'),
            (('switch api', 'switch provider'), '🔀'),
            (('api catalog',), '📚'),
            (('api balance',), '🏦'),
            (('api key', 'master key', 'token'), '🔐'),
            (('howtovideo', 'how to video', 'setup video'), '🎥'),
            (('support link', 'chat with admin'), '📞'),
            (('usdt rate', 'exchange rate'), '💱'),
            (('plan usdt', 'plan price'), '💲'),
            (('my profile', 'profile'), '👤'),
            (('all orders', 'order history'), '📜'),
            (('add balance', 'deposit'), '💰'),
            (('wallet', 'balance'), '👛'),
            (('coupon', 'redeem'), '🎟️'),
            (('keys management',), '🗝️'),
            (('key', 'license'), '🔑'),
            (('product', 'catalog', 'stock'), '🔑'),
            (('shop', 'store'), '🛒'),
            (('plan', 'duration'), '⏳'),
            (('order', 'purchase'), '🧾'),
            (('payment', 'pay', 'upi'), '💳'),
            (('reseller',), '👑'),
            (('dashboard',), '📊'),
            (('spin', 'jackpot'), '🎰'),
            (('proof', 'verify'), '🔎'),
            (('support', 'ticket'), '🎧'),
            (('refer', 'reward', 'gift'), '🎁'),
            (('video', 'watch'), '🎬'),
            (('backup',), '💾'),
            (('restore',), '♻️'),
            (('setting', 'configure'), '⚙️'),
            (('stats', 'report', 'analytics'), '📈'),
            (('unban',), '🕊️'),
            (('ban', 'block'), '🚫'),
            (('broadcast', 'announcement'), '📢'),
            (('link', 'website'), '🔗'),
            (('price', 'rate', 'discount'), '🏷️'),
            (('add', 'create', 'new'), '➕'),
            (('edit', 'set', 'update', 'change'), '✏️'),
            (('save', 'confirm', 'enable'), '✅'),
            (('disable', 'off'), '🔴'),
            (('help', 'how to'), '📖'),
        )
        for words, candidate in rules:
            if any(word in low for word in words):
                icon = candidate
                break
    if not icon:
        icon = '🔗' if url else ('🧰' if cb.startswith('admin_') else '🔸')
    return f'{icon} {label}'


def plain_premium_markup(markup):
    if not isinstance(markup, InlineKeyboardMarkup):
        return markup
    rows = []
    for row in markup.inline_keyboard:
        converted = []
        for b in row:
            raw = b.to_dict()
            raw.pop('style', None)
            raw.pop('icon_custom_emoji_id', None)
            raw['text'] = normal_button_label(b.text, b.callback_data, b.url)
            converted.append(InlineKeyboardButton.de_json(raw, None))
        rows.append(converted)
    return InlineKeyboardMarkup(rows)


def inr_only_display(value):
    """Convert legacy USD/USDT display amounts into INR without changing ledger units."""
    if not isinstance(value, str):
        return value
    rate = usdt_rate()
    # Hide redundant USDT equivalent where INR is already printed.
    value = re.sub(r'\s*\|\s*(?:\$)?[\d,.]+\s*(?:USDT|USD)\b', '', value, flags=re.I)
    value = re.sub(r'\s*\(\s*₹[\d,.]+\s*(?:INR)?\s*\)', '', value, flags=re.I)
    def convert(m):
        try:
            number = float(m.group(1).replace(',', ''))
            return f'₹{number * rate:.2f}'
        except ValueError:
            return m.group(0)
    value = re.sub(r'(?<![\w₹])\$?([\d,]+(?:\.\d+)?)\s*(?:USDT|USD)\b', convert, value, flags=re.I)
    value = re.sub(r'\$([\d,]+(?:\.\d+)?)(?!\w)', convert, value)
    value = re.sub(r'(?i)1\s*USDT\s*=\s*₹[\d,.]+', '', value)
    value = re.sub(r'(?i)\b(?:USDT|USD) Wallet Deposit\b', 'INR Wallet Deposit', value)
    return value


class StoreBot(ExtBot):
    async def _post(self, endpoint, data=None, *args, **kwargs):
        # Per-bot branding, applied to outgoing Telegram text and captions.
        if data:
            data = dict(data)
            store = get_setting('store_display_name', 'ALL STORE SHOP BOT').strip() or 'ALL STORE SHOP BOT'
            username = get_setting('bot_public_username', '').strip().lstrip('@')
            for field in ('text', 'caption'):
                if isinstance(data.get(field), str):
                    data[field] = inr_only_display(data[field].replace('ALL STORE SHOP BOT', store).replace('All STORE SHOP BOT', store))
                    if username:
                        data[field] = data[field].replace('@AllStoreShopBot', '@' + username).replace('t.me/AllStoreShopBot', 't.me/' + username)
        if data and not premium_enabled():
            data = dict(data)
            for field in ('text', 'caption', 'explanation'):
                if field in data:
                    data[field] = plain_premium_text(data[field])
            if 'reply_markup' in data:
                data['reply_markup'] = plain_premium_markup(data['reply_markup'])
        return await super()._post(endpoint, data, *args, **kwargs)


def custom_emoji(emoji_id, fallback):
    return f'<tg-emoji emoji-id="{emoji_id}">{fallback}</tg-emoji>' if premium_enabled() else fallback


def UPLOAD_SCREENSHOT_TEXT(amount):
    """Upload-screenshot prompt with the bot's own premium emojis."""
    return (
        f"{custom_emoji('5116093437300442328','📤')} <b>UPLOAD YOUR PAYMENT SCREENSHOT NOW</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{custom_emoji('5987583383021034169','💵')} <b>Payment Amount:</b> ₹{float(amount):.2f}\n\n"
        f"{custom_emoji('5933624480520736900','🇬🇧')} Please upload your payment screenshot here.\n\n"
        f"{custom_emoji('6145295789015964970','🇮🇳')} अपना पेमेंट स्क्रीनशॉट यहाँ भेजें।"
    )


def build_welcome_text(name, bal, uid):
    """HTML welcome caption with Telegram custom emoji entities."""
    n = html.escape(str(name or "User"))
    store = custom_emoji('5983399041197675256', '🏪')
    hello = custom_emoji('5994502837327892086', '👋')
    key = custom_emoji('6005570495603282482', '🔑')
    catalog = custom_emoji('5983399041197675256', '🛍')
    delivery = custom_emoji('6008104758236156926', '⚡')
    payment = custom_emoji('5987583383021034169', '💳')
    referral = custom_emoji('6030822047150512346', '🎁')
    support = custom_emoji('6019523512908124649', '🛡')
    return (
        f"{store} — ALL STORE SHOP BOT — {store}\n\n"
        f"{hello} Hello, {n}!\n\n"
        f"{key} Premium digital keys, instant delivery.\n\n"
        f"— {catalog} Wide product catalog\n"
        f"— {delivery} Instant key delivery\n"
        f"— {payment} 100% secure payments\n"
        f"— {referral} Referrals & spin-to-win\n"
        f"— {support} 24/7 admin support\n\n"
        "Tap any button below to begin."
    )


def build_support_text():
    e = custom_emoji
    return (f"{e('6030848053177486888','🛟')} <b>ALL STORE SHOP BOT — Support</b>\n\n"
            f"{e('6041921818896372382','🎧')} Our team is here to help you.\n\n"
            "<b>We can assist with:</b>\n"
            f"— {e('6005570495603282482','🔑')} Orders &amp; key delivery\n"
            f"— {e('5987583383021034169','💰')} Payments &amp; balance\n"
            f"— {e('5985598781712767394','❓')} Product questions\n"
            f"— {e('5988023995125993550','⚙️')} Any other issue\n\n"
            f"{e('5985616167740379273','⏱️')} Typical reply time: within a few hours.\n\n"
            f"{e('5963087934696459905','👇')} Tap a button below to contact us directly.\n"
            f"\n{e('5116093437300442328','🎫')} Open a support ticket to message our team inside this bot.")


def build_balance_added_text(amount, new_balance, amount_label=None):
    amount_label = amount_label if amount_label is not None else f"{amount:g}"
    e = custom_emoji
    return (f"{e('5776375003280838798','✅')} <b>Balance Added</b> {e('5776375003280838798','✅')}\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{e('5994502837327892086','💵')} Amount Added: ₹{float(amount_label):.2f}\n"
            f"{e('5974217466270716579','💼')} New Balance: ₹{new_balance * usdt_rate():.2f}\n\n"
            f"{e('5879841310902324730','🛍')} Send /start to shop now")


def build_balance_removed_text(amount_inr, new_balance_inr):
    e = custom_emoji
    return (f"{e('5985346521103604145','❌')} <b>Balance Deducted</b> {e('5985346521103604145','❌')}\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{e('5987583383021034169','💸')} Amount Deducted: ₹{float(amount_inr):.2f}\n"
            f"{e('5974217466270716579','💼')} New Balance: ₹{float(new_balance_inr):.2f}\n\n"
            f"{e('5879841310902324730','📞')} Contact support if you have any questions")


def build_manual_reseller_upgrade_text():
    e = custom_emoji
    return (f"{e('5776375003280838798','🌟')} <b>Account Updated</b> {e('5776375003280838798','🌟')}\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{e('6008104758236156926','✅')} You are a Reseller now\n"
            f"{e('5994352358853709217','💎')} Enjoy your special discounted prices\n"
            f"{e('5956561916573782596','🛍')} Tap Shop Now to buy")


def build_manual_reseller_removed_text():
    e = custom_emoji
    return (f"{e('5881702736843511327','⚠️')} <b>Account Updated</b> {e('5881702736843511327','⚠️')}\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{e('5985346521103604145','❌')} Your Reseller status has been removed\n"
            f"{e('6008104758236156926','🛍')} You will now see normal pricing")


def build_low_balance_qr_caption(item_name, plan_label, price, deficit):
    is_reseller = plan_label is None
    lines = [
        "📈 *Payment Qr Generated*",
        "━━━━━━━━━━━━━━━━━━━━",
        "",
    ]
    if is_reseller:
        lines.append(f"💡 *For:* {md_escape(item_name)}")
    else:
        lines.append(f"📦 *Product:* {md_escape(item_name)}")
        lines.append(f"⏱️ *Plan:* {md_escape(plan_label)}")
    lines.append(f"💵 *Price:* ₹{fmt_amount(price)}")
    lines.append(f"💰 *Need To Pay:* ₹{fmt_amount(deficit)}")
    lines.append("")
    if is_reseller:
        lines.append(f"💳 Pay exactly ₹{fmt_amount(deficit)} to get Reseller instantly")
    else:
        lines.append(f"💳 Pay exactly ₹{fmt_amount(deficit)} to receive your key instantly")
        lines.append("")
        lines.append("━━━━━━━━━━━━━━━━━━━━")
    return "\n".join(lines)


# ============================================================
# BUTTON HELPERS
# ============================================================
# Telegram coloured-button styles: "primary" (blue), "success" (green), "danger" (red).
# Sent through api_kwargs so it works on any python-telegram-bot version (no emoji ids used).
_DANGER_CB_PREFIXES = (
    "main_menu", "cancel_qr", "admin_cancel", "admin_back", "admin_main_panel",
    "del_prod_", "del_plan_", "deladmin_", "apkclear_", "remkeydel_",
    "remcustprice_del_", "stockout_toggle_", "demo_video_",
)
_DANGER_TEXT = re.compile(
    r"\b(back|cancel|close|delete|remove|clear|reject|decline|disable|stop|wipe|reset|ban user|gameplay video)\b",
    re.IGNORECASE,
)
_SUCCESS_TEXT = re.compile(
    r"\b(shop now|confirm|buy|pay|upi|add|save|approve|accept|yes|enable|unban|download|"
    r"submit|deposit|verify|redeem|upgrade|reply|spin now|get files|reseller dashboard)\b",
    re.IGNORECASE,
)


def _button_color_category(callback_data=None):
    cb = str(callback_data or "").lower()
    if cb.startswith("shop_prod_"):
        return "product"
    if cb.startswith(("buy_final_", "child_checkout_", "main_checkout_")):
        return "plan"
    if cb.startswith("demo_video_") or "gameplay" in cb:
        return "gameplay"
    return "menu"


# Per-action and per-product color overrides. Telegram supports only these
# three button styles: primary (blue), success (green), danger (red).
_COLOR_ACTION_LABELS = {
    "user_shop": "Shop",
    "user_profile": "Profile",
    "user_add_balance": "Add Balance",
    "deposit_custom": "Deposit",
    "user_upgrade_reseller": "Reseller",
    "user_reseller_upgrade_now": "Upgrade Reseller",
    "user_history": "All History / Orders",
    "user_how_to_use": "How To Buy",
    "user_refer_earn": "Referral",
    "user_support": "Support",
    "user_lucky_spin": "Lucky Spin",
    "user_top_buyers": "Top Buyers",
    "user_reseller_dashboard": "Reseller Dashboard",
    "user_get_files": "Get Files",
    "user_open_ticket": "Open Support Ticket",
    "user_export_orders": "Export Orders",
    "user_spin_now": "Spin Now",
    "user_top_buyers_refresh": "Refresh Top Buyers",
}

def configured_button_style(text, callback_data=None, fallback=None):
    cb = str(callback_data or "")
    selected = ""
    if cb.startswith("shop_prod_"):
        pid = cb[len("shop_prod_"):]
        selected = get_setting("button_color_product_" + pid, "")
    elif cb in _COLOR_ACTION_LABELS:
        selected = get_setting("button_color_action_" + cb, "")
    if not selected:
        category = _button_color_category(callback_data)
        selected = get_setting("button_color_" + category, "")
    if selected in ("primary", "success", "danger"):
        return selected
    return fallback or pick_style(text, callback_data)


def pick_style(text, callback_data=None):
    """Product = green, plan = blue, video/back/cancel = red."""
    t = str(text or "")
    c = str(callback_data or "").lower()
    if c.startswith(_DANGER_CB_PREFIXES) or _DANGER_TEXT.search(t) or "cancel" in c or "back" in c:
        return "danger"
    if c == "user_top_buyers":
        return "success"
    if c == "user_shop":
        return "primary"
    if c in ("user_upgrade_reseller", "user_reseller_upgrade_now", "user_reseller_dashboard"):
        return "success"
    if c.startswith("order_pay_upi_") or c == "order_redeem_coupon":
        return "primary"
    if c.startswith("wallet_pay_"):
        return "success"
    if c.startswith("shop_prod_"):
        return "success"
    if c.startswith("buy_final_") or re.match(r"^\s*⏱", t):
        return "primary"
    if c.startswith(("admin_price_pick_prod_", "admin_price_pick_product_")):
        return "success"
    if _SUCCESS_TEXT.search(t):
        return "success"
    return "success"  # All other menu buttons green by default


# Custom emoji IDs for the main menu and navigation.
_MENU_ICON_IDS = {
    "user_shop": "6181528992118481286",
    "user_profile": "5920344347152224466",
    "user_add_balance": "5987880246865565644",
    "deposit_custom": "5879841310902324730",
    "user_upgrade_reseller": "5807868868886009920",
    "user_reseller_upgrade_now": "6034962180875490251",
    "user_history": "5956561916573782596",
    "user_how_to_use": "6181365993814631107",
    "user_refer_earn": "5199749070830197566",
    "user_support": "6183854704024364028",
    "user_lucky_spin": "5436223446092634865",
    "user_top_buyers": "6183460383076917284",
    "user_top_buyers_refresh": "5433878454078556670",
    "user_reseller_dashboard": "5807868868886009920",
}
_PROOFS_ICON = "5994378914636500516"
_PRODUCT_ICON = "6005570495603282482"
_BACK_CANCEL_ICON = "5877536313623711363"


def _clean_button_label(value):
    """Remove pictographic emoji from button text; premium icons are separate."""
    result = []
    for ch in str(value):
        cp = ord(ch)
        if (0x1F000 <= cp <= 0x1FAFF or 0x2600 <= cp <= 0x27BF
                or cp in (0xFE0F, 0xFE0E, 0x200D, 0x20E3)
                or 0x1F1E6 <= cp <= 0x1F1FF):
            continue
        result.append(ch)
    return " ".join("".join(result).split())


# Premium icons for admin submenu actions; main panel uses ADMIN_PANEL_EMOJIS.
_ADMIN_ACTION_ICONS = {
    'admin_lineup_prod': '6183642167567720390',
    'admin_plan_variant': '6183539290216079895',
    'admin_my_resellers': '6183460383076917284',
    'admin_bot_stats': '6183460383076917284',
    'admin_set_prod_apks': '6183799393435527486',
    'admin_toggle_reseller_menu': '6183539290216079895',
}

# Distinct premium icons for each admin action, including nested menus.
_ADMIN_ICON_BY_WORD = (
    ('broadcast', '6039422865189638057'), ('restore', '6028115612163641653'),
    ('backup', '5890925363067886150'), ('coupon', '5987802868734760945'),
    ('payment', '5116648080787112958'), ('upi', '6183574246954901047'),
    ('price', '5920332557466997677'), ('reseller', '5778647930038653243'),
    ('balance', '5987583383021034169'), ('product', '5890925363067886150'),
    ('plan', '6183539290216079895'), ('key', '6005570495603282482'),
    ('stock', '5231012545799666522'), ('video', '5118744200921219799'),
    ('emoji', '6037397706505195857'), ('channel', '5994378914636500516'),
    ('link', '5994378914636500516'), ('api', '6183799393435527486'),
    ('admin', '5805553606635559688'), ('user', '5316992572680320646'),
    ('ticket', '6032636795387121097'), ('bot', '5805550320985578625'),
    ('setting', '5904258298764334001'), ('report', '6183460383076917284'),
    ('stats', '6183460383076917284'), ('offer', '6030822047150512346'),
    ('spin', '5436223446092634865'), ('ban', '5767288287001580715'),
    ('layout', '6183642167567720390'), ('support', '6183854704024364028'),
)
_ADMIN_ICON_BY_ACTION = (
    ('remove', '6183453343625518791'), ('delete', '6183453343625518791'),
    ('deactivate', '6183453343625518791'), ('add', '6183945817460580876'),
    ('create', '6183945817460580876'), ('edit', '6041731551845159060'),
    ('change', '6041731551845159060'), ('set', '6041731551845159060'),
    ('check', '5231012545799666522'), ('view', '6037397706505195857'),
    ('export', '5875206779196935950'), ('import', '6183799393435527486'),
)
def _admin_icon(label, cb):
    cb = str(cb or '').lower()
    label = _clean_button_label(label).lower()
    if cb in ADMIN_PANEL_EMOJIS:
        return ADMIN_PANEL_EMOJIS[cb]
    if cb in _ADMIN_ACTION_ICONS:
        return _ADMIN_ACTION_ICONS[cb]
    # Prefer the feature being managed, then the action. This prevents
    # all nested buttons from sharing the same default lock icon.
    for word, emoji_id in _ADMIN_ICON_BY_WORD:
        if word in label or word in cb:
            return emoji_id
    for word, emoji_id in _ADMIN_ICON_BY_ACTION:
        if word in label or word in cb:
            return emoji_id
    return '6028435952299413210'


def _broadcast_button_icon(label):
    raw = str(label or '')
    low = _clean_button_label(raw).lower()
    emoji_map = (
        ('🛒', '6181528992118481286'), ('💰', '5987583383021034169'),
        ('💳', '5116648080787112958'), ('📦', '5890925363067886150'),
        ('🎁', '6030822047150512346'), ('🎟', '5987802868734760945'),
        ('👤', '5316992572680320646'), ('📢', '6039422865189638057'),
        ('🔗', '5994378914636500516'), ('📥', '5875206779196935950'),
        ('⚙', '5904258298764334001'), ('🔑', '6005570495603282482'),
        ('🎧', '6183854704024364028'), ('🏆', '6183460383076917284'),
    )
    for glyph, emoji_id in emoji_map:
        if glyph in raw:
            return emoji_id
    for word, emoji_id in _ADMIN_ICON_BY_WORD:
        if word in low:
            return emoji_id
    return '6028435952299413210'


def _button_icon(text, callback_data=None):
    label = _clean_button_label(text).lower()
    cb = str(callback_data or "").lower()
    if (re.search(r"\b(back|cancel)\b", label)
            or "back" in cb or "cancel" in cb or cb == "main_menu"):
        return _BACK_CANCEL_ICON
    if cb.startswith(('child_checkout_', 'main_checkout_')):
        return "6008104758236156926"  # Continue to Confirmation: same premium icon in both bots
    if cb.startswith('child_confirm_'):
        return "5776375003280838798"  # Confirm success
    if cb == "user_open_ticket":
        return "6032636795387121097"
    if cb.startswith("ticket_reply_"):
        return "5879841310902324730"
    if cb == "user_export_orders":
        return "5875206779196935950"
    if cb.startswith("user_history_page_"):
        return "5352759161945867747" if cb.rsplit("_", 1)[-1] == "0" else None
    if cb == "deposit_method_manual":
        return "6329943292133777958"
    if cb.startswith("manualdep_approve_"):
        return "5776375003280838798"
    if cb.startswith("manualdep_recheck_"):
        return "5231012545799666522"
    if cb.startswith("manualdep_reject_"):
        return "5985346521103604145"
    if cb == "deposit_method_auto":
        return "6178984906895400412"
    if cb == "deposit_custom":
        return "5879841310902324730"
    if cb.startswith("order_pay_upi_"):
        return "6183574246954901047"
    if cb.startswith("wallet_pay_"):
        return "5116648080787112958"  # Premium wallet/payment icon
    if cb in ("order_redeem_coupon", "profile_redeem_coupon"):
        return "5987802868734760945"
    if cb.startswith(("deposit_usdt_", "deposit_inr_")):
        return "6037249452824072506"
    if cb.startswith("shop_prod_"):
        return None  # cart is shown as ordinary product label
    if cb.startswith("buy_final_"):
        return "5843799474362652262"
    if cb.startswith("demo_video_") or "gameplay video" in label or "check gameplay" in label:
        return "5118744200921219799"
    return _MENU_ICON_IDS.get(cb)


def button(text, callback_data, style=None, maintenance=False):
    if str(text).strip().lower().startswith("previous"):
        icon_override = "5352759161945867747"
    elif str(text).strip().lower().startswith("next"):
        icon_override = "5355075407743826720"
    else:
        icon_override = None
    cb = str(callback_data or "")
    if cb.startswith(('child_checkout_', 'main_checkout_')):
        style = 'primary'
    elif cb.startswith('child_confirm_'):
        style = 'success'
    elif cb == "user_top_buyers": style = "success"
    elif cb == "user_shop": style = "primary"
    elif cb.startswith("shop_prod_"): style = configured_button_style(text, callback_data, "danger" if maintenance else "success")
    elif cb.startswith("buy_final_"): style = configured_button_style(text, callback_data, "success")
    elif cb.startswith("demo_video_"): style = configured_button_style(text, callback_data, "danger")
    elif cb.startswith("order_pay_upi_") or cb == "order_redeem_coupon": style = "success"
    elif cb.startswith("wallet_pay_"): style = "primary" if str(text).strip().lower() == "retry" else "success"  # Green Pay With Balance; Retry stays blue
    elif cb in ("user_upgrade_reseller", "user_reseller_upgrade_now", "user_reseller_dashboard"): style = "success"
    icon = "5886366951067883092" if maintenance else _button_icon(text, callback_data)
    icon = icon_override or icon
    if cb.startswith("admin_"):
        icon = _admin_icon(text, cb)
    if cb == 'admin_main_panel':
        icon = '6312045059604750982'
    if re.search(r"\b(back|previous)\b", str(text), re.I) or cb == "admin_back_panel":
        icon = "5352759161945867747"
    if str(callback_data or "") == "user_open_ticket":
        style = "primary"
    if icon == _BACK_CANCEL_ICON or re.search(r"\b(back|previous)\b", str(text), re.I) or "back" in cb.lower():
        style = "danger"
    else:
        style = configured_button_style(text, callback_data, style)
    # Pay With Balance / Pay Using Balance must always be green (admin colour overrides ignored).
    if cb.startswith("wallet_pay_") and str(text).strip().lower() != "retry":
        style = "success"
    if maintenance and cb.startswith("shop_prod_") and get_setting(
            "button_color_product_" + cb[len("shop_prod_"):], "") not in ("primary", "success", "danger"):
        style = "danger"
    kwargs = {"style": style} if button_colors_enabled() else {}
    if icon and premium_enabled():
        kwargs["icon_custom_emoji_id"] = icon
    label = _clean_button_label(text) if premium_enabled() else normal_button_label(text, callback_data)
    return InlineKeyboardButton(text=label, callback_data=callback_data, api_kwargs=kwargs)


def product_emoji_button(text, callback_data, emoji_id, style="success", maintenance=False):
    """Premium ON: original product emoji unless temporarily hidden.
    Premium OFF: ordinary shopping cart, without premium button metadata.
    """
    effective_style = "danger" if maintenance else style
    if not premium_enabled():
        return InlineKeyboardButton(text="🛒 " + _clean_button_label(text), callback_data=callback_data)
    stored = str(emoji_id or "").strip()
    if get_setting("hide_product_emojis", "0") == "1":
        stored = "6005570495603282482"
    b = button(text, callback_data, style=effective_style, maintenance=maintenance)
    if stored.startswith("unicode:"):
        return InlineKeyboardButton(text=stored[len("unicode:"):] + " " + b.text,
                                    callback_data=callback_data, api_kwargs=dict(b.api_kwargs or {}))
    if stored.isdigit():
        kwargs = dict(b.api_kwargs or {})
        kwargs["icon_custom_emoji_id"] = stored
        return InlineKeyboardButton(text=b.text, callback_data=callback_data, api_kwargs=kwargs)
    return b


def url_button(text, url, style=None):
    cleaned = _clean_button_label(text)
    style = "success" if re.search(r"buy\s*now", cleaned, re.I) else (style or pick_style(text, None))
    icon = "6181528992118481286" if cleaned.lower() == "buy now" else ("5443038326535759644" if cleaned.lower() == "chat with admin" else ("4916086774649848789" if "join updates" in cleaned.lower() else (_PROOFS_ICON if "check proofs" in cleaned.lower() else _button_icon(text))))
    kwargs = {"style": ("danger" if icon == _BACK_CANCEL_ICON else style)} if button_colors_enabled() else {}
    if icon and premium_enabled():
        kwargs["icon_custom_emoji_id"] = icon
    return InlineKeyboardButton(text=cleaned if premium_enabled() else normal_button_label(text, url=url), url=url, api_kwargs=kwargs)


def back_button(callback_data="admin_back_panel", text="Back"):
    return button(f"🔙 {text}", callback_data, style="danger")


def cancel_button_keyboard():
    return InlineKeyboardMarkup([[button("❌ Cancel", "admin_cancel_flow", style="danger")]])


def zigzag_rows(buttons):
    """Lay buttons out two per row (never a lone single-button row unless the
    final row has an odd leftover button)."""
    rows = []
    for i in range(0, len(buttons), 2):
        chunk = buttons[i:i + 2]
        row = []
        for col, (lbl, cb) in enumerate(chunk):
            st = pick_style(lbl, cb)
            row.append(button(lbl, cb, style=st))
        rows.append(row)
    return rows


async def send_txt_file(bot, chat_id, text, filename, caption=None, parse_mode=None):
    """Send a plain-text string to a chat as a .txt document."""
    bio = io.BytesIO(text.encode("utf-8"))
    bio.name = filename
    await bot.send_document(chat_id=chat_id, document=bio, filename=filename, caption=caption, parse_mode=parse_mode)


# ============================================================
# DATABASE
# ============================================================
_DB_CONN = None


def get_db_conn():
    global _DB_CONN
    if _DB_CONN is None:
        _DB_CONN = sqlite3.connect(DB_PATH, check_same_thread=False, timeout=30)
        _DB_CONN.row_factory = None
        _DB_CONN.execute("PRAGMA journal_mode=WAL")
        _DB_CONN.execute("PRAGMA synchronous=NORMAL")
        _DB_CONN.execute("PRAGMA busy_timeout=30000")
        _DB_CONN.execute("PRAGMA foreign_keys=ON")
        _DB_CONN.execute("PRAGMA temp_store=MEMORY")
    return _DB_CONN


def init_db():
    conn = sqlite3.connect(DB_PATH, timeout=30)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA synchronous=NORMAL")
    conn.execute("PRAGMA busy_timeout=30000")
    conn.execute("PRAGMA foreign_keys=ON")
    cursor = conn.cursor()

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS users (
            user_id INTEGER PRIMARY KEY,
            username TEXT,
            full_name TEXT,
            balance REAL DEFAULT 0.0,
            is_reseller INTEGER DEFAULT 0,
            total_deposit REAL DEFAULT 0.0,
            referred_by INTEGER DEFAULT 0,
            has_purchased INTEGER DEFAULT 0,
            last_spin_time INTEGER DEFAULT 0,
            lang TEXT DEFAULT 'en'
        )
    """)
    for col_sql in [
        "ALTER TABLE users ADD COLUMN phone_number TEXT DEFAULT ''",
        "ALTER TABLE users ADD COLUMN is_verified INTEGER DEFAULT 0",
        "ALTER TABLE users ADD COLUMN verified_at TEXT DEFAULT NULL",
        "ALTER TABLE users ADD COLUMN is_banned INTEGER DEFAULT 0",
        "ALTER TABLE users ADD COLUMN ban_reason TEXT DEFAULT ''",
    ]:
        try:
            cursor.execute(col_sql)
            conn.commit()
        except Exception:
            pass

    # ===== admins table (broadcast-only admins) =====
    cursor.execute("""
        CREATE TABLE IF NOT EXISTS admins (
            user_id INTEGER PRIMARY KEY,
            added_by INTEGER DEFAULT 0,
            added_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
        )
    """)

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS products (
            pid TEXT PRIMARY KEY,
            name TEXT
        )
    """)
    for col_sql in [
        "ALTER TABLE products ADD COLUMN is_maintenance INTEGER DEFAULT 0",
        "ALTER TABLE products ADD COLUMN is_stock_out INTEGER DEFAULT 0",
        "ALTER TABLE products ADD COLUMN group_link TEXT DEFAULT ''",
        "ALTER TABLE products ADD COLUMN demo_video TEXT DEFAULT ''",
        "ALTER TABLE products ADD COLUMN description TEXT DEFAULT ''",
        "ALTER TABLE products ADD COLUMN apk_files TEXT DEFAULT ''",
        "ALTER TABLE products ADD COLUMN apk_links TEXT DEFAULT ''",
        "ALTER TABLE products ADD COLUMN apk_video TEXT DEFAULT ''",
        "ALTER TABLE products ADD COLUMN sort_order INTEGER DEFAULT 0",
        # ===== NEW: per-product offer =====
        "ALTER TABLE products ADD COLUMN offer_percent REAL DEFAULT 0",
        "ALTER TABLE products ADD COLUMN offer_target TEXT DEFAULT ''",
        "ALTER TABLE products ADD COLUMN variant_id TEXT DEFAULT ''",
        "ALTER TABLE products ADD COLUMN emoji_id TEXT DEFAULT ''",
    ]:
        try:
            cursor.execute(col_sql)
            conn.commit()
        except Exception:
            pass

    # ===== NEW: custom users list for a product offer =====
    cursor.execute("""
        CREATE TABLE IF NOT EXISTS product_offer_users (
            pid TEXT,
            user_id INTEGER,
            PRIMARY KEY (pid, user_id)
        )
    """)

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS plans (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            product_pid TEXT,
            duration TEXT,
            remote_duration TEXT,
            price REAL DEFAULT 0.0,
            reseller_price REAL DEFAULT 0.0
        )
    """)
    for col_sql in [
        "ALTER TABLE plans ADD COLUMN variant_id TEXT DEFAULT ''",
        "ALTER TABLE plans ADD COLUMN is_stock_out INTEGER DEFAULT 0",
        "ALTER TABLE plans ADD COLUMN main_plan_id INTEGER DEFAULT 0",
    ]:
        try:
            cursor.execute(col_sql)
            conn.commit()
        except Exception:
            pass

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS keys (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            product_pid TEXT,
            duration TEXT,
            key_value TEXT
        )
    """)

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS history (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER,
            item_name TEXT,
            key_value TEXT,
            price REAL,
            date TIMESTAMP DEFAULT CURRENT_TIMESTAMP
        )
    """)
    # Safe, additive migrations for purchase traceability.
    for col_sql in [
        "ALTER TABLE history ADD COLUMN order_id TEXT DEFAULT ''",
        "ALTER TABLE history ADD COLUMN purchase_method TEXT DEFAULT 'Manual Balance'",
        "ALTER TABLE history ADD COLUMN paid_usdt REAL DEFAULT 0",
    ]:
        try:
            cursor.execute(col_sql)
        except sqlite3.OperationalError:
            pass
    cursor.execute("""
        CREATE TABLE IF NOT EXISTS manual_stock_alert_state (
            product_pid TEXT NOT NULL,
            duration TEXT NOT NULL,
            alerted INTEGER NOT NULL DEFAULT 0,
            updated_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
            PRIMARY KEY (product_pid, duration)
        )
    """)

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS payments (
            order_id TEXT PRIMARY KEY,
            user_id INTEGER,
            amount REAL,
            status TEXT,
            plan_id INTEGER,
            purpose TEXT DEFAULT 'balance'
        )
    """)
    for col_sql in [
        "ALTER TABLE payments ADD COLUMN provider TEXT DEFAULT 'fampay'",
        "ALTER TABLE payments ADD COLUMN date TIMESTAMP",
        "ALTER TABLE payments ADD COLUMN qr_message_id INTEGER DEFAULT 0",
        "ALTER TABLE payments ADD COLUMN purchase_quantity INTEGER DEFAULT 1",
        "ALTER TABLE payments ADD COLUMN purchase_discount REAL DEFAULT 0",
    ]:
        try:
            cursor.execute(col_sql)
            conn.commit()
        except Exception:
            pass

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS manual_deposits (
            deposit_id TEXT PRIMARY KEY,
            user_id INTEGER NOT NULL,
            amount REAL NOT NULL,
            status TEXT NOT NULL DEFAULT 'PENDING',
            screenshot_file_id TEXT NOT NULL,
            created_at TEXT DEFAULT CURRENT_TIMESTAMP,
            reviewed_at TEXT DEFAULT '',
            reviewed_by INTEGER DEFAULT 0
        )
    """)
    for col_sql in [
        "ALTER TABLE manual_deposits ADD COLUMN plan_id INTEGER",
        "ALTER TABLE manual_deposits ADD COLUMN purchase_quantity INTEGER DEFAULT 1",
        "ALTER TABLE manual_deposits ADD COLUMN purchase_discount REAL DEFAULT 0",
        "ALTER TABLE manual_deposits ADD COLUMN coupon_code TEXT DEFAULT ''",
        "ALTER TABLE manual_deposits ADD COLUMN purpose TEXT DEFAULT 'Wallet deposit'",
    ]:
        try:
            cursor.execute(col_sql)
            conn.commit()
        except Exception:
            pass
    cursor.execute("CREATE INDEX IF NOT EXISTS idx_manual_deposits_status ON manual_deposits(status)")
    cursor.execute("""
        CREATE TABLE IF NOT EXISTS binance_deposits (
            deposit_id TEXT PRIMARY KEY,
            user_id INTEGER NOT NULL,
            usdt_amount REAL NOT NULL,
            rate REAL NOT NULL DEFAULT 0,
            inr_value REAL NOT NULL DEFAULT 0,
            binance_id TEXT DEFAULT '',
            purpose TEXT DEFAULT 'Wallet deposit',
            screenshot_file_id TEXT NOT NULL,
            file_unique_id TEXT DEFAULT '',
            status TEXT NOT NULL DEFAULT 'PENDING',
            credited_inr REAL DEFAULT 0,
            credited_by INTEGER DEFAULT 0,
            created_at TEXT DEFAULT CURRENT_TIMESTAMP,
            credited_at TEXT DEFAULT ''
        )
    """)
    cursor.execute("CREATE INDEX IF NOT EXISTS idx_binance_deposits_user ON binance_deposits(user_id)")
    conn.commit()
    cursor.execute("CREATE TABLE IF NOT EXISTS deposit_bonuses (amount_cents INTEGER PRIMARY KEY, bonus_cents INTEGER NOT NULL CHECK(bonus_cents >= 0))")

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS custom_prices (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER,
            plan_id INTEGER,
            price REAL,
            UNIQUE(user_id, plan_id)
        )
    """)

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS tickets (
            ticket_id TEXT PRIMARY KEY,
            user_id INTEGER,
            status TEXT DEFAULT 'open',
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
        )
    """)

    for sql in ("ALTER TABLE tickets ADD COLUMN message_id INTEGER DEFAULT 0", "ALTER TABLE tickets ADD COLUMN replied INTEGER DEFAULT 0"):
        try:
            cursor.execute(sql)
        except sqlite3.OperationalError:
            pass

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS settings (
            key TEXT PRIMARY KEY,
            value TEXT
        )
    """)
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('reseller_upgrade_price', '83')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('how_to_use_video', '')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('fampay_upi', ?)", (DEFAULT_FAMPAY_UPI,))
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('fampay_api_key', ?)", (DEFAULT_FAMPAY_API_KEY,))
    cursor.execute("UPDATE settings SET value=? WHERE key='fampay_api_key' AND value='YOUR_FAMPAY_API_KEY_HERE'", (DEFAULT_FAMPAY_API_KEY,))
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('store_api_key', ?)", (DEFAULT_API_KEY,))
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('support_username', ?)", (DEFAULT_ADMIN_USERNAME,))
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('payment_provider', 'fampay')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('paytm_upi', 'paytm.s2y5t5z@pty')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('paytm_gateway_api_key', ?)", (os.getenv("PAYTM_GATEWAY_API_KEY", ""),))
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('paytm_merchant_id', 'AxEwQB85150250015921')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('paytm_merchant_key', ?)", (os.getenv('PAYTM_MERCHANT_KEY', ''),))
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('bot_maintenance', '0')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('payment_maintenance', '0')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('reseller_enabled', '1')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('all_reseller_price', '0')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('global_offer_percent', '0')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('ai_api_key', ?)", (DEFAULT_AI_API_KEY,))
    cursor.execute(
        "UPDATE settings SET value = ? WHERE key = 'ai_api_key' AND (value = ? OR value = '')",
        (DEFAULT_AI_API_KEY, OLD_DEFAULT_AI_API_KEY)
    )

    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('spin_balance_min', '0.1')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('spin_balance_max', '2')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('spin_coupon_min', '2')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('spin_coupon_max', '10')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('spin_balance_chance', '1')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('spin_coupon_chance', '2')")
    cursor.execute("INSERT OR IGNORE INTO settings (key, value) VALUES ('spin_coupon_validity_hours', '24')")
    cursor.execute("SELECT 1 FROM settings WHERE key = 'spin_odds_v2'")
    if not cursor.fetchone():
        cursor.execute("UPDATE settings SET value = '1' WHERE key = 'spin_balance_chance'")
        cursor.execute("UPDATE settings SET value = '2' WHERE key = 'spin_coupon_chance'")
        cursor.execute("INSERT OR REPLACE INTO settings (key, value) VALUES ('spin_odds_v2', '1')")

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS coupons (
            code TEXT PRIMARY KEY,
            discount_percent REAL,
            max_users INTEGER DEFAULT 1,
            used_count INTEGER DEFAULT 0,
            expires_at TIMESTAMP,
            source TEXT DEFAULT 'admin',
            owner_user_id INTEGER DEFAULT 0,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
        )
    """)
    try:
        cursor.execute("ALTER TABLE coupons ADD COLUMN is_active INTEGER NOT NULL DEFAULT 1")
    except sqlite3.OperationalError:
        pass
    cursor.execute("""
        CREATE TABLE IF NOT EXISTS coupon_uses (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            code TEXT,
            user_id INTEGER,
            used_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
        )
    """)

    for idx_sql in [
        "CREATE INDEX IF NOT EXISTS idx_history_user ON history(user_id)",
        "CREATE INDEX IF NOT EXISTS idx_history_date ON history(date)",
        "CREATE INDEX IF NOT EXISTS idx_plans_product ON plans(product_pid)",
        "CREATE INDEX IF NOT EXISTS idx_keys_product_dur ON keys(product_pid, duration)",
        "CREATE INDEX IF NOT EXISTS idx_payments_user ON payments(user_id)",
        "CREATE INDEX IF NOT EXISTS idx_coupon_uses_code ON coupon_uses(code)",
        "CREATE INDEX IF NOT EXISTS idx_coupon_uses_user ON coupon_uses(user_id)",
    ]:
        try:
            cursor.execute(idx_sql)
        except Exception:
            pass

    for sql in ("ALTER TABLE users ADD COLUMN usdt_balance REAL DEFAULT 0", "ALTER TABLE plans ADD COLUMN usdt_price REAL DEFAULT 0", "ALTER TABLE plans ADD COLUMN reseller_usdt_price REAL DEFAULT 0", "ALTER TABLE payments ADD COLUMN usdt_credit REAL DEFAULT 0"):
        try: cursor.execute(sql)
        except sqlite3.OperationalError: pass
    cursor.execute("CREATE TABLE IF NOT EXISTS spin_daily_results (user_id INTEGER, spin_time INTEGER, result_text TEXT, PRIMARY KEY(user_id, spin_time))")
    cursor.execute("INSERT OR IGNORE INTO settings (key,value) VALUES ('usdt_rate','83')")
    cursor.execute("INSERT OR IGNORE INTO settings (key,value) VALUES ('bot_premium','1')")
    cursor.execute("INSERT OR IGNORE INTO settings (key,value) VALUES ('button_colors','1')")
    # One-time migration of existing INR wallets into USDT; do not repeat on restart.
    cursor.execute("SELECT value FROM settings WHERE key='legacy_wallet_migrated_usdt_v1'")
    if cursor.fetchone() is None:
        cursor.execute("SELECT value FROM settings WHERE key='usdt_rate'")
        rate = max(float(cursor.fetchone()[0]), 0.01)
        cursor.execute("UPDATE users SET usdt_balance=ROUND(COALESCE(usdt_balance,0)+COALESCE(balance,0)/?,6), balance=0 WHERE COALESCE(balance,0)>0", (rate,))
        cursor.execute("INSERT INTO settings(key,value) VALUES('legacy_wallet_migrated_usdt_v1','1')")

    # One-time reseller deposit counter reset (24 Oct 2026).
    # Historical payments/orders and wallet funds remain untouched.
    # Only deposits verified after this migration count toward reseller unlock.
    cursor.execute("SELECT 1 FROM settings WHERE key='reseller_deposit_reset_20261024_v1'")
    if cursor.fetchone() is None:
        cursor.execute("UPDATE users SET total_deposit=0")
        cursor.execute("INSERT INTO settings(key,value) VALUES('reseller_deposit_reset_20261024_v1',?)", (datetime.now(timezone.utc).isoformat(),))

    # Verification is permanent: never reset is_verified or phone_number on startup.
    # Existing verified users continue directly to the main menu.

    # Convert any legacy INR wallet funds on every restart, not only first migration.
    # Clearing balance in the same UPDATE prevents repeated crediting.
    cursor.execute("SELECT value FROM settings WHERE key='usdt_rate'")
    current_rate = max(float(cursor.fetchone()[0]), 0.01)
    cursor.execute("UPDATE users SET usdt_balance=ROUND(COALESCE(usdt_balance,0)+COALESCE(balance,0)/?,6), balance=0 WHERE COALESCE(balance,0)>0", (current_rate,))
    try:
        cursor.execute("ALTER TABLE payments ADD COLUMN purchase_wallet_used REAL DEFAULT 0")
    except sqlite3.OperationalError:
        pass
    conn.commit()
    conn.close()


init_db()

# ============================================================
# RESTORE MISSING PRODUCTS FROM OWNER'S RECOVERED DATABASE
# This snapshot restores only missing products/plans/keys.
# Existing users, wallets, orders and tickets are never overwritten.
# ============================================================
def restore_missing_catalog_from_snapshot():
    import base64 as _b64, zlib as _zlib, json as _json
    snapshot = _json.loads(_zlib.decompress(_b64.b64decode(
        """eNrtXFlz6sgZ/SsqvySpiRn1ol7yJjbvYBtjm5ubcskgQBeBMAjbODXz29MCL5LdkrvNbTKZyhuW5COOvvOt3eLfO9NZ1Ft04/nOP6x//ntnGvTEhx0Cd/5u7Uy8sZ/8VZ0FU6sSBv4ktn63GtHkPIri5IKuF/uDaLZMLnIb1fPmQdVqNBvWebN5kZwP5jdjL5jE/sSbdBMoWxwczKLF9CYMJqPk34ZxPJ3/49df49LY//WXM2c6Htvh40OEQaNaDhOQnj+Obu6Dnh8l15ddt+IO2q77OBIfa2X0jd9hPGnd1febw+7wW89u35Wfdn2vES78gVu5OseuGy2Pa/XbPmS8Pw8vf5w92bUE+XYRx9HkZh4vwxXP6SwYe4LN6qbzrmAdB9FkRS4Y30axdewPgvj7pDafWsfBxF9/KkeP6w/7vhfGQ6vszZ4vicTzEQCWG4bfJy2v71tX0WwUTAbfJyfisVgHPetXC056yYfnM8m9vWlwI6ySUJ7drOwxWYTh6sToph+EfmKrnZ3nA8mDzBx4fVTJgXtvFniTeA2zOjKPZvFNNBPY4ggSB6J+X9xn6s+6wr6JjUr269HYmw38+A199cUSuaQAk6PzaDFbGfj1SPbG4FkNKYRnNbxIaH2hvb5sHkfd0U20eLmoFz1Mwsjrvapm57e/W69ixSwt1lNhRN/aj6KRYa0eXe4/zOL76V0HBCdXZ0BBq943odWI9o+rh8gZ77p3uNx3cNzAEYgf3MrD48h1B4/RWf3yvjXcD5pDH8DqF7R6FCSKEx/KkZBra+r7vawkP9Xwy99CuluWJNyWJIlJTQJI06JsiUckgmdl6Hvx3HKno5Oo99PlqRIsQyHAcb8RPTnTh/lor972aTMUEbLuNe7mrhue/XDdw+GsO7y8rJ7w6Lo3q3Cbl90NJegu4shqPXjT54/rsxsK8/skiZ1utxstJuIeB5N57IWh5YqDp6G33LJu6ZZ06zCjukUkrduyF3qW0Op8Q7GCT2Jpp3ENZwvUOex3wclVm6vE0sMk7y/boDZ/2J22W8yFHCInPOvvjsW1d0HNdeOb+1b9ql5rkmYHDK7rP74QS1f6LUe9ZSLB3nwYPRcAJ1E3+j550202vzciqyHEbbWGwdNitHhTZ6LMjHDlMoVGNMq2pFFiVqOO/aE6vQpmvuF837/gJ4Pdx/GYnMBvF5cqtWknyfejs+ro8OqmDU54QMghPGPf+t8eQ1Gb3gSu696RM/fy6vbO6feXZ3fY+bFZbfqq1FZGqakAW5/5/pNv1Sb+WCjR+cUq+/M4fT54FMIV8dUqLwbzlZTL3kRUquXQ647CYB4/l6/PArYS5W852AJ7S0pmttkqgeVXCb9bRVL+yXVBQwg1jJ3jpvfkt87d3Vaw7D+06xPiXojCtJUE06C6GF16+/vt28gj4+Hjha5Qt62RbVWSDjQb7UBaI+5tV5Q33sQPDYe7y/HktjzYbS1bnafGVUehveleinDXJcOL1jE+KX/bZd3p4cG4Esbe/e21UBGtnLnuyN2rXfpP4L5z96OyO3n4Sriz1o7yfVIZeuO5lZeDn3Ov1fLjxVQh5xpTIt9WsDIqRJLpaMqzl7rQWJT6Q0cXsq021WgCYpBlUxATdcS9iC0HPatefm9VcbJ2WTu2DqpbsunLDd1KpdluXIjaxK3Uys3mkahKmlbZbSRVybFbOTo+aImzwLat/WajeW61Ks3zmri8fXzcsVq1Svu8tmV9bKtA+bo6gELq4WltfLPO/UfDWYdP+23/rOq64/qw8zRSyDrLoahd4C29DtG8hVrd9tnBEfUvnNnpJKqJInuZFNmRHy3q1+XmfP9g/8cJPn36WiP4UmRXZ97gXTuYHWCsm8ML8cGbjYQOPVFhn/v3wb2/qrjlxbj1V6vVjaa+9YtVT9qZv1nivNDn0nIncXDrpRPcH6AE31YEZMhkBHRwZnjsxZF14XvjfJn/OdOZsyVjcqOlMnHSxtxbBGHP2gsFqCWcd/5fsiS2ys2LlrVrQXsX2yNr77h53vk+YS+Hub0LwNvxfn+QfOOSeDpW5bxWPbhoCb936zVLBFir7rYuaq2L9cUrhG27/bZmSIBhs21VppzdF5mtHHo9P6eg/Ymt9mMygqfV/cHiftoZ3duLMT87P7s+RocTka4mFdFqL5YN+7J11Tu396vu6Omk+kdvtbekCUqNSgJnyp1rkbEHb3lAZOWD6KsxJFvkjA/27Mne7O5y3n44eTpRWTn8Vk4GNLdt+6b5+NB5HLsno2vILmrT04O5uHYQnIgi50f1qN5hHf/x4Im5fV79f5GzsbC3tapDjbbunEjGjOuF8tNZ9LjcuNp5V8RD+/KwUzk5Gj/A5t7nk/KjWnU8Ox3wq0aDdTrtRjRc3JDzh3GLuu5eZ09c262IIn7QuQjql/th6/Ry0F/Ei4vNV8azEyKlhUj3deXSch6fxZosObb87mLmv1uTrEaTv8RWe+5baSVve0X9j9+LquTrzJakc3GTnlWJ0qs+IqSYTd3XyVajH7fx6HruXreuhtfnx9dnw2MUHS6dB7d6KK4vT246l+HF+PD04ZYfud3Ts7Ovjzc/biJS3HnUGvmhH69Cb3RvVRbiUY+DJ+829F8X3RVk+l9fUofgzyBclt2eNBS3jcbW9U+Ouae0dhcczIeD9oHTeVIZ16PrpBINrmuDzvSkulu+fzoqH93W+gdRRLsPbmURHLju5HL4UL/tDYKwEy/p4OHi/zXFxqqGfwJV08wSfGKM9aM/Dkb+3Pprw3/428+QtQh6rVgE+ZvWYjoVD/F/bKoC0Z/A1Jmm6DCIF+uFn5VH/fwp2ccodS6i1DBY1Jfjp2Hv9uYescpNZemjYfwkolS3JTqfQa9fu+x9G7Y6/t6UNpZPf/B+GeL/VV38Sxyeht7kebv46r+TLP3y9TL7x3uLmffyhIFV9Zar9nkm7B37N+9PdlrJysHLwoEw1YoX5CXHWf3T3A/D5Hk9nwCo5ACJjeeLbtefzz8aYfWNFvNe/AphlxBIQ787CcjKC163Y31KERVRRLkUHVYCSEYRshLWokgkFEkBQwTfGCIVhrSIIc1lCCgrIakVKS45UIci/UARlFgBRUrfKOKPFNdbxz/otECmy3kS8mbPIe/lRsgpYS6VKV15tTI/AB2ZTmkBRQjeKDoqFFEBRZRLUciUQhlFTEoA6nHUFSrmbxSJCkVaQJHmUgSMllahWRJtxBmgR1Iq1XytghJ+I0mVpGoXadXOpQkJKHEoV6uzPqNBk32gCUsEFdBMuySQhJ3nJ6eXPOZpgkR4o5QfwpoRVabTIl9EqZwBsBK3z7NGhhsXDxDIuBG0OTeOCrgRJ8XNUeL2eb6YZ4XplJg0FQqZrWl/nR0sshwooRQ5LiG33hef1d2+qL7yVfl69vUmuESlWVAUAFTL6ZAtMR5wCozHUrWMrUQPFdJDH+khVuJSehCVENLjB2RJkBclwZQ4IVAiSAoJko8ECcsLK3xd3mgQlFWjRYEFp5I8hGr6hMUChRKF2nmRk9J1UNegiCT5zy7iSFNZHiJFH9RKDIDTEmXSAENgCWE9glhCkBcleJLK8FCWHRy4IUFRpBFpdoBEM35Kyhe75BS5YCqCQkeJnGZ6SNoIJmUHMFsXbur0mFYjAUSzmaJHZPTsjQMMFD6Qk/406RFZAIVFzgdSvSCkSvy+EGBEjkA8J0c4WjmQyCJoNna9p5/u55kaQ03vwzntAwK69kMy7yusPNP65ErsdN2P8XUel8iTagZPIo2dRV0DTFUwSFbBrF+T2FCfeD2E+yhPR7ONt3X9L61OBNT46amT53BDSJObLLbwokkaShVnCCpx0+yKhLrl5Ij2/EUiTKeIXKqbRUiJm25XxHK4AW1VIklXxGCR16XZSSqW1/cHstJbvyAgU+W7fkg+bLH1aOn2QiAVKpG0UuGbJgKUM+8UaQ4TrUApGwc6RewyJiNK7HRHEE5OmsPaZYpsEMgL+6B0mKRK7HTdTXiVfDiGHV16VOJvsGgKkR50IkkWX+9W17Td6l3eShQmyc46CR6zHRGXBxfGpU6YWkLLckVEwtUusGSKKbZVmCrYsYgpymOaDD2l7Xs+1492RUW9UXbmiWXZHbIvhBwr2Rae5khzKEJNYxIm8UumuJKEoRI/FeG+5wdwDkEK5WsQ+Qy5dp5PFTEYKVFUUex7ijBXplB0v1oypbZEpnbRDDRtRaymUlwoUywniWGeUDEqET2SH6tRXLSuC0s45YuOLIWsc27W3S6aR7WG9buFX9+5kHpl5rI0Y0ZKUDp4IrwEsA5hJsuZjKtVqFSaMjddb6F5BYFu3OGyoROlioGHMiVyuq1FkvZ5zoqLQ7ToyYZOmCquuVCuRE+33OE0b6iGmGZeBLZuxMHp9kJmPsx/xrKLXJ187ZLqnifLigArDtUQ5kr8tNddYK73gXVzp06Qb7L3ADlA0YAFAoX4I0FRisoJEl0Lcqi7JsHS3ZQ0W3wkqD33xc9rDx8bKlpCegRlcyenaFU37YFEkvP5T1j3JLkOiIlefJGNRQFT7fWJo8JP3wF53nYKLh+LFhDEurvUMh5IiApBfX0yeUeMchriXH7yRaWi9J4ZZlAleepPfZPuIS/DQ00Dyqoz6iimeESYmgd+Up4t3/kfytvWBEVuRHoEZduaCC6aIaZHNoSrueAnJVqWIER5WygBh9oWlG1oKuLH0wakUG1ZFxdt3Xo9+RZh2Lsw97Zk6GhaEHKtGg2W7PTKC5V1vozJc0RhisiO73O6o2Thk2uZz4Ha4+B0kUaxEj9UxA994IfyKhhxQq9EA1iaIaBqhqCOEj9SxI984OewvAoNrtd7Nfg5uikiQ48qylMvgNp5AZTrZkCAZSmQFzURPKNPpqhPrQAKOMmpQEFiWqbHUNrlFgRQkE7ysi6Xfli6htBev2qU10akz6c2H0D5uwS6MVS29aAowqQjKLNVCALHLmaYvSDliCg30NANKZKiOhSnVcqACkdkf8Ixe8FrO4hyOBJacvCGHJmjuNTLoApF/JkZsdSMyaxX/j4B061nJL5YmC1YulpjSIUk+cyORGpHwJycVdIk3upNnmSbuYrWY+wMS6zCkn/GkktZQkjfLfm9zaXIprYU2VV1MZE5SmEHfsby3RVvm0hIzuZmKIzJ+EY0UUF0FfVpxi2J0ojm0yHpuwaDJ3FVXoAzqFnCcSwhSIq2jWYIyppg7ZeYMjkD5u9a43DDeFq0AmynaTEFWp++uPRuxYVJpxZEdyy6CS2uQOvTl5Xeb2HOeUciyfF8S8S4rWKvoheU3k6+1SgsZ5AGMTFts+TF1pG/TL/Xqr2LWfz/zb0XLta/UOKeHlQB2GV17lRsUNv5bP+wLjCwy6jGsLvz2cZdXWCnXKHAyQKzn/IoYNWuMycDzH8GcN2pupRxngKWBZSiV3YzuEf+MuHMKKAEU5CCBQBoLjJmgPdr1+Vjt1pDVbezW2N2ueo6Thqe6bc/mRu0ao2q1Wm2z632QTUNzG1TwMAUMDQFjEwBY1PAjilgYgqYmgJmpoANeZ6ol00BA1PA0BQwMgWMTQE7poCJKWCmP19SROamkIFtDBkYQ4bGkJExZGwM2TGGTIwhU2PIxnwQGPNBaMwHoTEfhMZ8EBrzQWjMB6ExH4TGfBDSL4wlFaGZOWhuDBrZ5qCBOWhoDhqZg8bmoB1z0MQctDlvROa8EZnzRmzOG7E5b8TmvBGb80ZszhuxOW/E5rwRU/11SUVkZgyZm0J2bGPIwBgyNIaMjCFjY8iOMWRiDNmYDzrGfNAx5oPEmA8SYz5IjPkgMeaDxJgPEmM+SIz5IKH6u5AUkZkxZG4KmdrGkIExZGgMGRlDxsaQHWPIxBiyMR+kxnyQGvNBZswHmTEfZMZ8kBnzQWbMB5kxH2TGfJBR/V3VisjMGDI3hay2oeVLyMAYMjSGjIwhY2PIjjFkYgzZmA9yYz7ITfkgsm1jyMAYMjSGjIwhY2PIjjFkYgyZ6r96o4jMjCFzU8hqe2e+hAyMIUNjyMgYMjaG7BhDJsaQjfkgMOaDwJgPQmM+CI35IDTmg9CYD0JjPgiN+SA05oOy+XPxzxFlcK/Pa3u7DACy6zgc79agDXc++bGcwl9z+gheYdXyLq/UyC62Hbrz279++w9B4BaM"""
    )).decode('utf-8'))
    with DB_LOCK:
        conn = get_db_conn()
        try:
            conn.execute('BEGIN IMMEDIATE')
            conn.execute("CREATE TABLE IF NOT EXISTS deleted_catalog_products (pid TEXT PRIMARY KEY)")
            deleted_pids = {r[0] for r in conn.execute("SELECT pid FROM deleted_catalog_products")}
            # Restore only rows whose original identifiers are absent.
            for table in ('products', 'plans', 'keys'):
                columns = {row[1] for row in conn.execute('PRAGMA table_info(' + table + ')')}
                for row in snapshot[table]:
                    if str(row.get("pid") if table == "products" else row.get("product_pid")) in deleted_pids:
                        continue
                    if table == 'keys':
                        # Do not duplicate a key that is already present.
                        if conn.execute('SELECT 1 FROM keys WHERE product_pid=? AND duration=? AND key_value=? LIMIT 1',
                            (row['product_pid'], row['duration'], row['key_value'])).fetchone():
                            continue
                    cols = [k for k in row if k in columns]
                    quoted = ','.join('"' + k + '"' for k in cols)
                    placeholders = ','.join('?' for _ in cols)
                    conn.execute(f'INSERT OR IGNORE INTO {table} ({quoted}) VALUES ({placeholders})',
                                 [row[k] for k in cols])
            conn.commit()
        except Exception:
            conn.rollback()
            logging.exception('Catalog recovery failed; database unchanged')
            raise

if not IS_CHILD_BOT:
    restore_missing_catalog_from_snapshot()


# ============================================================
# HELPERS & API
# ============================================================
def get_user(user_id, username=None, full_name=None, referrer_id=0):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT user_id, username, full_name, balance, is_reseller, total_deposit, referred_by, has_purchased, last_spin_time, lang, phone_number, is_verified, is_banned, ban_reason FROM users WHERE user_id = ?", (user_id,))
    user = cursor.fetchone()
    if not user:
        ref_by = referrer_id if (referrer_id and referrer_id != user_id) else 0
        cursor.execute("INSERT INTO users (user_id, username, full_name, referred_by, lang) VALUES (?, ?, ?, ?, 'en')", (user_id, username, full_name, ref_by))
        conn.commit()
        user = (user_id, username, full_name, 0.0, 0, 0.0, ref_by, 0, 0, 'en', '', 0, 0, '')
    else:
        updated_uname = username if username is not None else (user[1] if len(user) > 1 and user[1] is not None else "")
        updated_fname = full_name if full_name is not None else (user[2] if len(user) > 2 and user[2] is not None else "")
        if updated_uname != user[1] or updated_fname != user[2]:
            cursor.execute("UPDATE users SET username = ?, full_name = ? WHERE user_id = ?", (updated_uname, updated_fname, user_id))
            conn.commit()

        u_bal = user[3] if len(user) > 3 and user[3] is not None else 0.0
        u_reseller = user[4] if len(user) > 4 and user[4] is not None else 0
        u_deposit = user[5] if len(user) > 5 and user[5] is not None else 0.0
        u_ref = user[6] if len(user) > 6 and user[6] is not None else 0
        u_purchased = user[7] if len(user) > 7 and user[7] is not None else 0
        u_spin = user[8] if len(user) > 8 and user[8] is not None else 0
        u_lang = user[9] if len(user) > 9 and user[9] is not None else 'en'
        u_phone = user[10] if len(user) > 10 and user[10] is not None else ''
        u_verified = user[11] if len(user) > 11 and user[11] is not None else 0
        u_banned = user[12] if len(user) > 12 and user[12] is not None else 0
        u_ban_reason = user[13] if len(user) > 13 and user[13] is not None else ''
        user = (user[0], updated_uname, updated_fname, u_bal, u_reseller, u_deposit, u_ref, u_purchased, u_spin, u_lang, u_phone, u_verified, u_banned, u_ban_reason)
    return user


def is_user_verified(user_row):
    return bool(user_row and len(user_row) > 11 and user_row[11])


def is_user_banned(user_row):
    return bool(user_row and len(user_row) > 12 and user_row[12])


def update_balance(user_id, amount, count_as_deposit=False):
    conn = get_db_conn()
    cursor = conn.cursor()
    if count_as_deposit and amount > 0:
        cursor.execute("UPDATE users SET balance = balance + ?, total_deposit = total_deposit + ? WHERE user_id = ?", (amount, amount, user_id))
    else:
        cursor.execute("UPDATE users SET balance = balance + ? WHERE user_id = ?", (amount, user_id))
    conn.execute("UPDATE users SET is_reseller=1 WHERE user_id=? AND COALESCE(is_reseller,0)=0 AND COALESCE(total_deposit,0)+0.000001>=?", (user_id, max(get_reseller_price(), 0.01)))
    conn.commit()


def get_setting(key, default=""):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT value FROM settings WHERE key = ?", (key,))
    res = cursor.fetchone()
    return res[0] if res is not None else str(default)


def set_setting(key, value):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("INSERT OR REPLACE INTO settings (key, value) VALUES (?, ?)", (key, str(value)))
    conn.commit()


def usdt_rate():
    try: return max(0.01, float(get_setting('usdt_rate', '83')))
    except (ValueError, TypeError): return 83.0


def wallet_usdt(uid):
    """Atomically migrate any newly credited legacy INR wallet into USDT."""
    with DB_LOCK:
        conn = get_db_conn()
        row = conn.execute("SELECT balance,usdt_balance FROM users WHERE user_id=?", (uid,)).fetchone()
        if not row:
            return 0.0
        if float(row[0] or 0) > 0:
            conn.execute("UPDATE users SET usdt_balance=ROUND(COALESCE(usdt_balance,0)+balance/?,6), balance=0 WHERE user_id=? AND balance>0", (usdt_rate(), uid))
            conn.commit()
            row = conn.execute("SELECT balance,usdt_balance FROM users WHERE user_id=?", (uid,)).fetchone()
        return float(row[1] or 0)


def plan_usdt(plan_id, reseller=False):
    """Use configured USDT price; fall back to INR equivalent for legacy plans."""
    row = get_db_conn().execute(
        "SELECT usdt_price,reseller_usdt_price,price,reseller_price FROM plans WHERE id=?", (plan_id,)
    ).fetchone()
    if not row:
        return 0.0
    explicit = float((row[1] if reseller else row[0]) or 0)
    if explicit > 0:
        return explicit
    inr = float((row[3] if reseller else row[2]) or 0)
    return round(inr / usdt_rate(), 4) if inr > 0 else 0.0


def fund_usdt_from_inr(uid, required):
    """Convert only the INR shortfall, atomically; never create a negative wallet."""
    with DB_LOCK:
        conn = get_db_conn()
        try:
            conn.execute("BEGIN IMMEDIATE")
            row = conn.execute("SELECT balance,usdt_balance FROM users WHERE user_id=?", (uid,)).fetchone()
            if not row:
                conn.rollback()
                return False
            inr, usdt = map(lambda x: float(x or 0), row)
            missing = max(0.0, required - usdt)
            if missing <= 0:
                conn.commit()
                return True
            needed_inr = missing * usdt_rate()
            if inr + 1e-7 < needed_inr:
                conn.rollback()
                return False
            conn.execute("UPDATE users SET balance=balance-?, usdt_balance=usdt_balance+? WHERE user_id=?",
                         (needed_inr, missing, uid))
            conn.commit()
            return True
        except Exception:
            conn.rollback()
            raise


def get_reseller_price():
    try:
        return float(get_setting('reseller_upgrade_price', '83'))
    except (TypeError, ValueError):
        return 449.0


def get_upi():
    return (get_setting('fampay_upi', '') or '').strip()


def get_fampay_upi():
    # Payment Settings screen used this name but it was never defined (NameError ->
    # the screen silently failed to open). Alias to the stored FamPay UPI ID.
    return get_upi()


def get_fampay_api_key():
    return (get_setting('fampay_api_key', '') or '').strip()


def get_store_api_key():
    # API credentials are private per main-bot database; child bots never inherit them.
    if IS_CHILD_BOT:
        return ''
    return (get_setting("store_api_key", "") or "").strip()


def get_ai_api_key():
    return (get_setting('ai_api_key', DEFAULT_AI_API_KEY) or '').strip()


def get_support_username():
    return (get_setting('support_username', DEFAULT_ADMIN_USERNAME) or '').strip()


def is_bot_maintenance():
    return (get_setting('bot_maintenance', '0') or '0').strip() == '1'


def set_bot_maintenance(flag_on: bool):
    set_setting('bot_maintenance', '1' if flag_on else '0')


def is_payment_maintenance():
    return (get_setting('payment_maintenance', '0') or '0').strip() == '1'


def set_payment_maintenance(flag_on: bool):
    set_setting('payment_maintenance', '1' if flag_on else '0')


def is_reseller_enabled():
    return (get_setting('reseller_enabled', '1') or '1').strip() == '1'


def set_reseller_enabled(flag_on: bool):
    set_setting('reseller_enabled', '1' if flag_on else '0')


def is_all_reseller_price():
    return (get_setting('all_reseller_price', '0') or '0').strip() == '1'


def set_all_reseller_price(flag_on: bool):
    set_setting('all_reseller_price', '1' if flag_on else '0')


def is_free_reseller():
    return get_setting('free_reseller', '0') == '1'


def today_deposit_inr(uid):
    """Verified wallet deposits during the current India calendar day (INR).

    Legacy USDT-labelled wallet payments are counted using their actual INR
    payment amount. Purchase QR payments are not wallet deposits.
    """
    ist = timezone(timedelta(hours=5, minutes=30))
    start_ist = datetime.combine(datetime.now(ist).date(), datetime.min.time(), tzinfo=ist)
    start_utc = start_ist.astimezone(timezone.utc)
    end_utc = start_utc + timedelta(days=1)
    with DB_LOCK:
        rows = get_db_conn().execute("""SELECT amount, date FROM payments
            WHERE user_id=? AND UPPER(TRIM(COALESCE(status,''))) IN ('SUCCESS','COMPLETED','PAID')
            AND (LOWER(TRIM(COALESCE(purpose,''))) IN
                ('balance','deposit','add_balance','wallet','wallet_deposit','reseller')
                OR LOWER(TRIM(COALESCE(purpose,''))) LIKE 'usdt_balance:%')""", (uid,)).fetchall()
    total = 0.0
    for amount, raw_date in rows:
        if not raw_date:
            continue
        try:
            dt = datetime.fromisoformat(str(raw_date).strip().replace('Z', '+00:00'))
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)  # SQLite datetime('now') is UTC
            dt = dt.astimezone(timezone.utc)
            if start_utc <= dt < end_utc:
                total += float(amount or 0)
        except (ValueError, TypeError, OverflowError):
            logging.warning('Invalid deposit timestamp for user %s: %r', uid, raw_date)
    return round(total + 1e-9, 2)


def wallet_inr(uid):
    return round(wallet_usdt(uid) * usdt_rate() + 1e-9, 2)


def plan_inr(plan_id, reseller=False):
    row = get_db_conn().execute('SELECT price,reseller_price FROM plans WHERE id=?',(plan_id,)).fetchone()
    return float(row[1 if reseller else 0] or 0) if row else 0.0


def get_global_offer_percent():
    try:
        val = float(get_setting('global_offer_percent', '0') or 0)
    except (TypeError, ValueError):
        val = 0.0
    if val < 0:
        val = 0.0
    if val > 100:
        val = 100.0
    return val


def set_global_offer_percent(pct):
    set_setting('global_offer_percent', str(pct))


# ============================================================
# PER-PRODUCT OFFER (NEW)
# target: 'reseller' | 'users' | 'custom' | 'all'
# ============================================================
OFFER_TARGET_LABELS = {
    "reseller": "👑 Reseller",
    "users": "👤 Users (Non-Reseller)",
    "custom": "🎯 Custom Users",
    "all": "🌍 All Users",
}


def fmt_pct(x):
    try:
        v = float(x)
    except (TypeError, ValueError):
        return str(x)
    return str(int(v)) if v == int(v) else f"{v:.2f}".rstrip("0").rstrip(".")


def get_product_offer(pid):
    """Returns (percent, target) for a product. (0, '') if no offer."""
    if not pid:
        return 0.0, ""
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT offer_percent, offer_target FROM products WHERE pid = ?", (pid,))
    row = cursor.fetchone()
    if not row:
        return 0.0, ""
    try:
        pct = float(row[0] or 0)
    except (TypeError, ValueError):
        pct = 0.0
    target = (row[1] or "").strip()
    if pct <= 0 or target not in OFFER_TARGET_LABELS:
        return 0.0, ""
    return min(pct, 100.0), target


def get_product_offer_custom_users(pid):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT user_id FROM product_offer_users WHERE pid = ? ORDER BY user_id", (pid,))
    return [r[0] for r in cursor.fetchall()]


def get_product_offer_percent_for_user(pid, user_id, is_reseller):
    """Offer % that applies to THIS user on THIS product (0 if not eligible)."""
    pct, target = get_product_offer(pid)
    if pct <= 0:
        return 0.0
    if target == "all":
        return pct
    if target == "reseller":
        return pct if is_reseller else 0.0
    if target == "users":
        return 0.0 if is_reseller else pct
    if target == "custom":
        conn = get_db_conn()
        cursor = conn.cursor()
        cursor.execute("SELECT 1 FROM product_offer_users WHERE pid = ? AND user_id = ?", (pid, user_id))
        return pct if cursor.fetchone() else 0.0
    return 0.0


def save_product_offer(pid, pct, target, user_ids=None):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("UPDATE products SET offer_percent = ?, offer_target = ? WHERE pid = ?", (pct, target, pid))
    cursor.execute("DELETE FROM product_offer_users WHERE pid = ?", (pid,))
    if target == "custom" and user_ids:
        for uid in user_ids:
            cursor.execute("INSERT OR IGNORE INTO product_offer_users (pid, user_id) VALUES (?, ?)", (pid, uid))
    conn.commit()


def clear_product_offer(pid):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("UPDATE products SET offer_percent = 0, offer_target = '' WHERE pid = ?", (pid,))
    cursor.execute("DELETE FROM product_offer_users WHERE pid = ?", (pid,))
    conn.commit()


# ============================================================
# ADMIN MANAGEMENT HELPERS
# ============================================================
def is_main_admin(user_id):
    """Owner — full access."""
    return user_id == ADMIN_ID


def is_broadcast_admin(user_id):
    """Appointed admin — full operational access except admin management."""
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT 1 FROM admins WHERE user_id = ?", (user_id,))
    return cursor.fetchone() is not None


def is_any_admin(user_id):
    """Owner or appointed admin."""
    return is_main_admin(user_id) or is_broadcast_admin(user_id)


def add_broadcast_admin(user_id, added_by=0):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute(
        "INSERT OR IGNORE INTO admins (user_id, added_by) VALUES (?, ?)",
        (user_id, added_by)
    )
    conn.commit()


def remove_broadcast_admin(user_id):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("DELETE FROM admins WHERE user_id = ?", (user_id,))
    conn.commit()
    return cursor.rowcount > 0


def get_all_broadcast_admins():
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("""
        SELECT admins.user_id, users.full_name, users.username
        FROM admins LEFT JOIN users ON admins.user_id = users.user_id
        ORDER BY admins.added_at
    """)
    return cursor.fetchall()


# ============================================================
# BAN MANAGEMENT HELPERS
# ============================================================
def ban_user(user_id, reason=""):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("UPDATE users SET is_banned = 1, ban_reason = ? WHERE user_id = ?", (reason, user_id))
    conn.commit()
    return cursor.rowcount > 0


def unban_user(user_id):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("UPDATE users SET is_banned = 0, ban_reason = '' WHERE user_id = ?", (user_id,))
    conn.commit()
    return cursor.rowcount > 0


def get_all_banned_users():
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT user_id, full_name, username, ban_reason FROM users WHERE is_banned = 1 ORDER BY user_id")
    return cursor.fetchall()


async def notify_user_banned(context, user_id, reason=""):
    text = (
        f"{custom_emoji('5774077015388852135', '🚫')} <b>YOU HAVE BEEN BANNED</b> {custom_emoji('5774077015388852135', '🚫')}\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        "❌ Your account has been banned by the admin.\n"
    )
    if reason:
        text += f"{custom_emoji('5904248647972820334', '📝')} <b>Reason:</b> {html.escape(str(reason))}\n"
    text += f"\n{custom_emoji('5774022692642492953', '📞')} If you think this is a mistake, contact support."
    try:
        await context.bot.send_message(chat_id=user_id, text=text, parse_mode="HTML")
        return True
    except Exception:
        logging.exception("Failed to notify user %s of ban", user_id)
        return False


async def notify_user_unbanned(context, user_id):
    text = (
        f"{custom_emoji('5776375003280838798', '✅')} <b>YOU HAVE BEEN UNBANNED</b> {custom_emoji('5776375003280838798', '✅')}\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{custom_emoji('5994502837327892086', '🎉')} Your account has been unbanned.\n"
        f"{custom_emoji('5879813604068298387', '🛍️')} You can now use the bot again.\n\n"
        "Send /start to begin shopping!"
    )
    try:
        await context.bot.send_message(chat_id=user_id, text=text, parse_mode="HTML")
        return True
    except Exception:
        logging.exception("Failed to notify user %s of unban", user_id)
        return False


# ============================================================
# LUCKY SPIN SETTINGS
# ============================================================
def get_spin_settings():
    return {
        'bal_min': float(get_setting('spin_balance_min', '0.1') or 0.1),
        'bal_max': float(get_setting('spin_balance_max', '2') or 2),
        'coup_min': float(get_setting('spin_coupon_min', '2') or 2),
        'coup_max': float(get_setting('spin_coupon_max', '10') or 10),
        'bal_chance': float(get_setting('spin_balance_chance', '1') or 1),
        'coup_chance': float(get_setting('spin_coupon_chance', '2') or 2),
        'coupon_validity_hours': float(get_setting('spin_coupon_validity_hours', '24') or 24),
    }


def set_spin_setting(key, value):
    set_setting(key, value)


# ============================================================
# COUPON SYSTEM
# ============================================================
def generate_coupon_code(prefix="WIN"):
    while True:
        code = prefix + "-" + "".join(random.choices(string.ascii_uppercase + string.digits, k=6))
        conn = get_db_conn()
        cursor = conn.cursor()
        cursor.execute("SELECT 1 FROM coupons WHERE code = ?", (code,))
        if not cursor.fetchone():
            return code


def create_coupon(discount_percent, max_users, valid_hours, source='admin', owner_user_id=0, prefix="WIN", code=None):
    if code:
        code = re.sub(r'[^A-Z0-9_-]', '', str(code).strip().upper())[:24]
        if len(code) < 3:
            raise ValueError("Coupon name must contain at least 3 letters or numbers.")
        if get_db_conn().execute("SELECT 1 FROM coupons WHERE code=?", (code,)).fetchone():
            raise ValueError("This coupon name already exists. Choose another name.")
    else:
        code = generate_coupon_code(prefix)
    hours = max(0.01, float(valid_hours))
    expires_at = (datetime.utcnow() + timedelta(hours=hours)).strftime("%Y-%m-%d %H:%M:%S")
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute(
        "INSERT INTO coupons (code, discount_percent, max_users, used_count, expires_at, source, owner_user_id, is_active) VALUES (?, ?, ?, 0, ?, ?, ?, 1)",
        (code, discount_percent, max_users, expires_at, source, owner_user_id)
    )
    conn.commit()
    return code, expires_at


def get_coupon(code):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute(
        "SELECT code, discount_percent, max_users, used_count, expires_at, source, owner_user_id FROM coupons WHERE code = ?",
        (code.strip().upper(),)
    )
    return cursor.fetchone()


def validate_coupon_for_user(code, user_id):
    row = get_coupon(code)
    if not row:
        return False, "❌ Invalid coupon code."
    if get_db_conn().execute("SELECT COALESCE(is_active,1) FROM coupons WHERE code=?", (row[0],)).fetchone()[0] != 1:
        return False, "❌ This coupon is deactivated."
    _, discount, max_users, used_count, expires_at, source, owner_uid = row
    try:
        exp_dt = datetime.strptime(str(expires_at)[:19], "%Y-%m-%d %H:%M:%S")
        if expires_at and datetime.utcnow() > exp_dt:
            return False, "❌ This coupon has expired."
    except Exception:
        pass
    if max_users is not None and used_count >= max_users:
        return False, "❌ This coupon has reached its max usage limit."
    if owner_uid and owner_uid != user_id:
        return False, "❌ This coupon is not valid for your account."
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT 1 FROM coupon_uses WHERE code = ? AND user_id = ?", (row[0], user_id))
    if cursor.fetchone():
        return False, "❌ You have already used this coupon."
    return True, row


def redeem_coupon_for_user(code, user_id):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("INSERT INTO coupon_uses (code, user_id) VALUES (?, ?)", (code, user_id))
    cursor.execute("UPDATE coupons SET used_count = used_count + 1 WHERE code = ?", (code,))
    conn.commit()


def get_available_coupon(user_id):
    """Select the best currently valid unused coupon for this account."""
    rows = get_db_conn().execute("""
        SELECT c.code FROM coupons c
        WHERE (COALESCE(c.owner_user_id,0)=0 OR c.owner_user_id=?)
          AND (c.max_users IS NULL OR c.used_count < c.max_users)
          AND NOT EXISTS (SELECT 1 FROM coupon_uses u WHERE u.code=c.code AND u.user_id=?)
        ORDER BY c.discount_percent DESC, c.expires_at ASC
    """, (user_id, user_id)).fetchall()
    for (code,) in rows:
        ok, row = validate_coupon_for_user(code, user_id)
        if ok:
            return {'code': row[0], 'discount': float(row[1])}
    return None


def refresh_order_coupon(context, user_id):
    """Preserve a valid manually selected coupon, otherwise auto-select one."""
    selected = context.user_data.get('order_coupon')
    if selected:
        ok, row = validate_coupon_for_user(selected['code'], user_id)
        if ok:
            selected = {'code': row[0], 'discount': float(row[1])}
            context.user_data['order_coupon'] = selected
            return selected
    context.user_data.pop('order_coupon', None)
    return None


async def notify_admin_coupon_used(context, user_id, coupon_row):
    code, discount, max_users, used_count, expires_at, source, owner_uid = coupon_row
    row = get_db_conn().execute("SELECT full_name, username FROM users WHERE user_id=?", (user_id,)).fetchone()
    name = html.escape(str(row[0] or 'N/A')) if row else 'N/A'
    username = '@' + html.escape(str(row[1]).lstrip('@')) if row and row[1] else 'N/A'
    e = custom_emoji
    message = (
        f"{e('5987802868734760945','🎟️')} <b>COUPON USED</b> {e('5987802868734760945','🎟️')}\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"{e('5776375003280838798','👤')} <b>Name:</b> {name}\n"
        f"{e('5778335621491723621','🏷️')} <b>Username:</b> {username}\n"
        f"{e('6247031650018927149','🆔')} <b>User ID:</b> {user_id}\n"
        f"{e('5807461353799030682','🎫')} <b>Coupon:</b> {html.escape(str(code))}\n"
        f"{e('6030822047150512346','💯')} <b>Coupon %:</b> {float(discount):.2f}%\n"
        f"{e('5875206779196935950','⏳')} <b>Expires:</b> {html.escape(to_ist_str(expires_at))} (IST)\n"
        f"{e('5879813604068298387','👥')} <b>Max Users:</b> {used_count}/{max_users}\n"
        "━━━━━━━━━━━━━━━━━━━━"
    )
    try:
        await context.bot.send_message(chat_id=ADMIN_ID, text=message, parse_mode='HTML')
    except Exception:
        logging.exception('Failed to notify admin of coupon use')


async def send_banned_notice(update: Update):
    if update.callback_query:
        try:
            await update.callback_query.answer("🚫 You are banned!", show_alert=True)
        except Exception:
            pass
        try:
            await update.callback_query.edit_message_text(BANNED_MSG, parse_mode="HTML")
            return
        except Exception:
            pass
        try:
            await update.callback_query.message.reply_text(BANNED_MSG, parse_mode="HTML")
        except Exception:
            pass
    elif update.effective_message:
        try:
            await update.effective_message.reply_text(BANNED_MSG, parse_mode="HTML")
        except Exception:
            pass


async def send_maintenance_notice(update: Update):
    if update.callback_query:
        try:
            await update.callback_query.answer()
        except Exception:
            pass
        try:
            await update.callback_query.edit_message_text(MAINTENANCE_MSG, parse_mode="HTML")
            return
        except Exception:
            pass
        try:
            await update.callback_query.message.reply_text(MAINTENANCE_MSG, parse_mode="HTML")
        except Exception:
            pass
    elif update.effective_message:
        try:
            await update.effective_message.reply_text(MAINTENANCE_MSG, parse_mode="HTML")
        except Exception:
            pass


IST_OFFSET = timedelta(hours=5, minutes=30)


def to_ist_str(utc_str):
    if not utc_str:
        return "N/A"
    try:
        dt = datetime.strptime(str(utc_str)[:19], "%Y-%m-%d %H:%M:%S")
    except Exception:
        return str(utc_str)
    ist_dt = dt + IST_OFFSET
    return ist_dt.strftime("%d %b %Y, %I:%M %p")


def generate_ticket_id():
    conn = get_db_conn()
    cursor = conn.cursor()
    while True:
        tid = "TKT-" + "".join(random.choices(string.ascii_uppercase + string.digits, k=6))
        cursor.execute("SELECT 1 FROM tickets WHERE ticket_id = ?", (tid,))
        if not cursor.fetchone():
            return tid


def get_payment_provider():
    p = (get_setting('payment_provider', 'fampay') or 'fampay').strip().lower()
    return p if p in ("fampay", "paytm") else "fampay"


def set_payment_provider(provider):
    """Switch the QR provider without modifying any customer wallet ledger.

    This changes only one settings row.  Never migrate balances or change
    exchange rates as a side effect of changing payment gateway.
    """
    provider = (provider or "").strip().lower()
    if provider not in ("fampay", "paytm"):
        provider = "fampay"
    with DB_LOCK:
        conn = get_db_conn()
        try:
            conn.execute("BEGIN IMMEDIATE")
            # Capture the exact stored values, not a rounded INR display.
            before = conn.execute(
                "SELECT user_id, balance, usdt_balance FROM users ORDER BY user_id"
            ).fetchall()
            conn.execute(
                "INSERT OR REPLACE INTO settings (key, value) VALUES ('payment_provider', ?)",
                (provider,)
            )
            after = conn.execute(
                "SELECT user_id, balance, usdt_balance FROM users ORDER BY user_id"
            ).fetchall()
            if before != after:
                raise RuntimeError('Gateway change blocked: wallet ledger changed')
            conn.commit()
        except Exception:
            conn.rollback()
            raise


def get_paytm_upi():
    return (get_setting('paytm_upi', '') or '').strip()


def get_paytm_merchant_id():
    return (get_setting('paytm_merchant_id', '') or '').strip()


def get_paytm_merchant_key():
    return (get_setting('paytm_merchant_key', '') or '').strip()


def get_paytm_gateway_api_key():
    return (get_setting('paytm_gateway_api_key', '') or '').strip()


def mask_secret(s):
    if not s:
        return "Not Set"
    if len(s) <= 8:
        return s[:2] + "*****" + s[-1:] if len(s) > 1 else s
    return f"{s[:5]}*****{s[-3:]}"


def get_custom_price(user_id, plan_id):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT price FROM custom_prices WHERE user_id = ? AND plan_id = ?", (user_id, plan_id))
    row = cursor.fetchone()
    return row[0] if row is not None else None


def set_custom_price(user_id, plan_id, price):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("INSERT OR REPLACE INTO custom_prices (user_id, plan_id, price) VALUES (?, ?, ?)", (user_id, plan_id, price))
    conn.commit()


def get_effective_price(user_id, plan_id, normal_price, reseller_price, is_reseller, pid=None):
    # 1) Custom price for this exact user+plan always wins
    custom = get_custom_price(user_id, plan_id)
    if custom is not None:
        return custom

    # 2) Base price (normal / reseller)
    if is_all_reseller_price():
        base = reseller_price
    else:
        base = reseller_price if is_reseller else normal_price

    # 3) NEW: per-product offer (only for the group the admin selected)
    if pid is None:
        try:
            conn = get_db_conn()
            cursor = conn.cursor()
            cursor.execute("SELECT product_pid FROM plans WHERE id = ?", (plan_id,))
            prow = cursor.fetchone()
            pid = prow[0] if prow else None
        except Exception:
            pid = None
    if pid:
        prod_offer = get_product_offer_percent_for_user(pid, user_id, bool(is_reseller))
        if prod_offer > 0:
            base = round(base * (1 - prod_offer / 100), 2)

    # 4) Global (all products) offer
    offer = get_global_offer_percent()
    if offer > 0:
        base = round(base * (1 - offer / 100), 2)
    return base


def get_effective_usdt_price(user_id, plan_id, is_reseller, pid=None):
    """Convert the FINAL INR offer price into wallet units, without double rounding."""
    row = get_db_conn().execute(
        "SELECT price,reseller_price,product_pid FROM plans WHERE id=?", (plan_id,)
    ).fetchone()
    if not row:
        return 0.0
    inr = get_effective_price(user_id, plan_id, float(row[0] or 0),
                              float(row[1] or 0), is_reseller, pid or row[2])
    return round(max(0.0, inr) / usdt_rate(), 8)


def is_low_balance_error(msg):
    if not msg:
        return False
    msg_l = str(msg).lower()
    keywords = ["insufficient", "low balance", "low_balance", "not enough balance",
                "add balance", "recharge", "out of stock", "no stock", "wallet balance"]
    return any(k in msg_l for k in keywords)


_CATALOG_CACHE = {"ts": 0.0, "items": None}
_CATALOG_TTL = 60  # seconds


def _api_error_message(result, raw="", status=None):
    """Pull a readable error out of {"ok": false, "error": {"message": ...}}."""
    detail = None
    if isinstance(result, dict):
        err = result.get("error")
        if isinstance(err, dict):
            detail = err.get("message") or err.get("code") or err.get("detail")
        elif err:
            detail = err
        detail = detail or result.get("message") or result.get("msg") or result.get("detail")
    if not detail:
        detail = (raw or "").strip()[:300] or "Unknown error"
    prefix = f"API HTTP {status}: " if status and status >= 400 else "API error: "
    return f"{prefix}{str(detail)[:500]}"


def _api_headers():
    return {
        "Authorization": f"Bearer {get_store_api_key()}",
        "Content-Type": "application/json",
        "Accept": "application/json",
        "User-Agent": "Mozilla/5.0 (compatible; ALL-STORE-SHOP-BOT/1.0)",
    }


def _api_get_sync(path):
    """GET helper (balance / catalog). Returns (ok, data_or_message). Retries transient failures."""
    if not get_store_api_key():
        return False, "API key is not configured. Set it in Admin -> Settings -> Auto API Setting."
    last = "API request failed."
    for attempt in range(1, 4):
        retry = False
        try:
            response = _get_api_http_session().get(f"{API_URL}{path}", headers=_api_headers(), timeout=(5, 15))
        except requests.RequestException as exc:
            last = f"API request failed: {exc}"
            retry = True
        else:
            raw = response.text or ""
            try:
                result = response.json()
            except ValueError:
                last = _api_error_message(None, raw, response.status_code)
                retry = True  # HTML / empty body from the provider is usually a temporary hiccup
            else:
                if response.status_code in _API_RETRY_STATUS:
                    last = _api_error_message(result if isinstance(result, dict) else None, raw, response.status_code)
                    retry = True
                elif not isinstance(result, dict) or not (result.get("ok") is True or result.get("success") is True):
                    return False, _api_error_message(result, raw, response.status_code)
                else:
                    return True, result.get("data", result)
        if not retry or attempt >= 3:
            break
        time.sleep(1.0 * attempt)
    return False, last


def _normalize_catalog(data):
    """Flatten whatever shape /catalog returns into [{id, name, price}, ...]."""
    id_keys = ("id", "product_id", "pid", "variant_id")
    name_keys = ("name", "title", "product_name", "product", "label")
    dur_keys = ("duration", "variant", "plan", "validity", "period")
    price_keys = ("price", "rate", "cost", "amount", "selling_price")
    child_keys = ("variants", "plans", "durations", "items", "products", "catalog", "list", "data")
    out, seen = [], set()

    def first(d, keys):
        for k in keys:
            v = d.get(k)
            if v not in (None, "") and not isinstance(v, (dict, list)):
                return v
        return None

    def walk(node, parent_name=""):
        if isinstance(node, list):
            for it in node:
                walk(it, parent_name)
            return
        if not isinstance(node, dict):
            return
        cid = first(node, id_keys)
        name = first(node, name_keys)
        has_children = any(isinstance(node.get(k), (list, dict)) for k in child_keys)
        if cid is not None and str(cid).strip().isdigit() and (name is not None or parent_name) and not has_children:
            label = str(name if name is not None else parent_name).strip()
            dur = first(node, dur_keys)
            if dur is not None and str(dur).lower() not in label.lower():
                label = f"{label} {dur}".strip()
            if parent_name and name is not None and parent_name.lower() not in label.lower():
                label = f"{parent_name} {label}".strip()
            try:
                price = float(first(node, price_keys))
            except (TypeError, ValueError):
                price = None
            cid_s = str(int(str(cid).strip()))
            if cid_s not in seen:
                seen.add(cid_s)
                out.append({"id": cid_s, "name": label, "price": price})
            return
        next_parent = str(name).strip() if name is not None else parent_name
        for k in child_keys:
            if isinstance(node.get(k), (list, dict)):
                walk(node[k], next_parent)
        if not has_children:
            for v in node.values():
                if isinstance(v, (list, dict)):
                    walk(v, next_parent)

    walk(data)
    out.sort(key=lambda x: int(x["id"]))
    return out


def get_api_catalog_sync(force=False):
    now = time.time()
    if not force and _CATALOG_CACHE["items"] is not None and now - _CATALOG_CACHE["ts"] < _CATALOG_TTL:
        return True, _CATALOG_CACHE["items"]
    ok, data = _api_get_sync("/catalog")
    if not ok:
        if _CATALOG_CACHE["items"]:
            return True, _CATALOG_CACHE["items"]  # provider hiccup: keep showing the last good catalog
        return False, data
    items = _normalize_catalog(data)
    if not items:
        return False, "Catalog is empty or has an unrecognized format. Use 'Enter ID Manually' instead."
    _CATALOG_CACHE["ts"] = now
    _CATALOG_CACHE["items"] = items
    return True, items


async def get_api_catalog(force=False):
    return await asyncio.to_thread(get_api_catalog_sync, force)


async def get_api_balance():
    ok, data = await asyncio.to_thread(_api_get_sync, "/balance")
    if not ok:
        return False, data
    if isinstance(data, dict):
        for k in ("balance", "amount", "wallet", "credits"):
            if data.get(k) not in (None, ""):
                return True, str(data[k])
        return True, ", ".join(f"{k}: {v}" for k, v in data.items())
    return True, str(data)


_API_RETRY_STATUS = (408, 425, 429, 500, 502, 503, 504)
_API_BUY_ATTEMPTS = 3
_API_KEY_FIELDS = ("keys", "licenses", "license_keys", "key", "license", "license_key")


def _extract_api_keys(data, _depth=0):
    """Pull delivered key strings out of whatever shape the provider returns."""
    if _depth > 4 or data is None:
        return []
    if isinstance(data, (str, int)):
        s = str(data).strip()
        return [s] if s else []
    out = []
    if isinstance(data, list):
        for it in data:
            found = _extract_api_keys(it, _depth + 1)
            if not found and isinstance(it, dict) and it.get("code"):
                found = [str(it["code"]).strip()]
            out.extend(found)
        return out
    if isinstance(data, dict):
        for f in _API_KEY_FIELDS:
            if data.get(f) not in (None, "", [], {}):
                out.extend(_extract_api_keys(data[f], _depth + 1))
        if not out:
            for f in ("data", "order", "orders", "items", "result", "results"):
                if isinstance(data.get(f), (dict, list)):
                    out.extend(_extract_api_keys(data[f], _depth + 1))
    return out


def _call_reseller_api_sync(variant_id, quantity=1, idempotency_key=None):
    """Generate KPPANEL keys using the documented product_id/quantity payload."""
    pid_s = str(variant_id or "").strip()
    if not pid_s.isdigit() or int(pid_s) <= 0:
        return False, "Product ID is missing. Set this plan's API Product ID in Admin -> API Management."
    api_key = get_store_api_key()
    if not api_key:
        return False, "KPPANEL API key is not configured. Set it in Admin -> Settings -> API Management."
    try:
        qty = int(quantity)
    except (TypeError, ValueError):
        return False, "Invalid quantity."
    if not 1 <= qty <= 100:
        return False, "Quantity must be between 1 and 100."
    payload = {"product_id": int(pid_s), "quantity": qty}
    try:
        response = _get_api_http_session().post(
            f"{API_URL}/generate",
            headers={"Authorization": f"Bearer {api_key}", "Content-Type": "application/json", "Accept": "application/json"},
            json=payload, timeout=(8, 35))
        raw = response.text or ""
        try:
            res = response.json()
        except ValueError:
            return False, _api_error_message(None, raw, response.status_code)
        if response.status_code >= 400 or not isinstance(res, dict) or res.get("ok") is not True:
            return False, _api_error_message(res if isinstance(res, dict) else None, raw, response.status_code)
        keys = _extract_api_keys(res.get("data", res))
        if len(keys) != qty:
            return False, f"API accepted the request but returned {len(keys)} key(s) for {qty} requested. Contact admin before retrying."
        return True, "\n".join(keys)
    except requests.RequestException as exc:
        return False, f"API request outcome is uncertain ({type(exc).__name__}). Check KPPANEL order history before retrying."


async def call_reseller_api(variant_id, quantity=1, idempotency_key=None):
    return await asyncio.to_thread(_call_reseller_api_sync, variant_id, quantity, idempotency_key)


def manual_only_mode():
    """Managed child bots default to manual; existing API settings are retained."""
    # Child bots are permanently manual-only. Only the main owner can
    # configure the child mode from Manage Bots -> Add/View Bot.
    if IS_CHILD_BOT:
        return get_setting("manual_only_mode", "1") == "1"
    return get_setting('manual_only_mode', os.getenv('STORE_MANUAL_ONLY', '0')) == '1'


def get_reseller_api_provider():
    return "kppanel"


async def process_referral_reward(context: ContextTypes.DEFAULT_TYPE, user_id: int):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT referred_by, has_purchased FROM users WHERE user_id = ?", (user_id,))
    row = cursor.fetchone()
    if row:
        referred_by, has_purchased = row[0], row[1]
        if has_purchased == 0:
            cursor.execute("UPDATE users SET has_purchased = 1 WHERE user_id = ?", (user_id,))
            conn.commit()
            if referred_by and referred_by > 0 and referred_by != user_id:
                cursor.execute("UPDATE users SET balance = balance + 1.0 WHERE user_id = ?", (referred_by,))
                conn.commit()
                try:
                    await context.bot.send_message(
                        chat_id=referred_by,
                        text="🎉 **Referral Reward Credited!**\n\nA user you referred made their first purchase! **₹1.00** has been added to your balance.",
                        parse_mode="Markdown"
                    )
                except Exception as e:
                    logging.error(f"Failed to send referral reward alert: {e}")


def _display_purchase_method(purchase_type):
    raw = str(purchase_type or "").lower()
    if "api" in raw:
        return "API Purchase"
    if "key" in raw and "manual" in raw:
        return "Manual Key Purchase"
    return "Manual Balance Purchase"


def _now_ist():
    """Return current time in India Standard Time, independent of server timezone."""
    if ZoneInfo is not None:
        return datetime.now(ZoneInfo("Asia/Kolkata"))
    return datetime.now(timezone(timedelta(hours=5, minutes=30)))


def _purchase_time_ist():
    return _now_ist().strftime("%d %b %Y, %I:%M %p IST")


def _new_order_id():
    return "ORD-" + (datetime.utcnow() + timedelta(hours=5, minutes=30)).strftime("%Y%m%d") + "-" + uuid.uuid4().hex[:8].upper()


def receipt_icon(emoji_id, fallback):
    return custom_emoji(emoji_id, fallback)


def receipt_line(emoji_id, fallback, label, value):
    return f"{receipt_icon(emoji_id, fallback)} {label}: {html.escape(str(value))}"


async def send_purchase_admin_alert(
    context: ContextTypes.DEFAULT_TYPE, user_id: int, prod_name: str,
    duration: str, key_delivered: str, cost: float, purchase_type: str,
    order_id: str = "", balance: float = None, status: str = "SUCCESS",
    failure_reason: str = "", api_version: str = "", payment_source: str = "Wallet", quantity: int = 1, total_paid_usdt: float = None
):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT full_name, username, balance, is_reseller FROM users WHERE user_id = ?", (user_id,))
    row = cursor.fetchone()
    full_name = str(row[0] or "N/A") if row else "N/A"
    username = ("@" + str(row[1])) if row and row[1] else "N/A"
    account_type = 'Reseller' if row and int(row[3] or 0) else 'User'
    remaining = balance if balance is not None else (row[2] if row and row[2] is not None else 0.0)
    method = _display_purchase_method(purchase_type)
    now = _purchase_time_ist()
    paid_usdt = 0.0
    if order_id:
        paid_row = conn.execute("SELECT paid_usdt FROM history WHERE order_id=? ORDER BY id DESC LIMIT 1", (order_id,)).fetchone()
        paid_usdt = float(paid_row[0] or 0) if paid_row else 0.0
    if total_paid_usdt is not None:
        paid_usdt = float(total_paid_usdt)
    if paid_usdt <= 0 and status == "SUCCESS":
        paid_usdt = round(float(cost) / usdt_rate(), 4)
    remaining_usdt = wallet_usdt(user_id)
    e = receipt_icon
    lines = [
        f"{e('6181528992118481286' if status == 'SUCCESS' else '5774077015388852135', '🛒')} <b>{'ORDER SUCCESSFUL' if status == 'SUCCESS' else 'ORDER FAILED'}</b>",
        "━━━━━━━━━━━━━━━━━━━━",
        receipt_line('5776375003280838798', '🧾', 'Order ID', order_id or 'N/A'), "",
        receipt_line('5987802868734760945', '👤', 'Customer', full_name),
        receipt_line('5985596818912712352', '🏷️', 'Username', username),
        receipt_line('6247031650018927149', '🆔', 'User ID', user_id),
        receipt_line('5807461353799030682', '💎', 'Account Type', account_type), "",
        receipt_line('6030822047150512346', '📦', 'Product', prod_name),
        receipt_line('5843799474362652262', '⏱️', 'Plan', duration),
        receipt_line('6005570495603282482', '🔑', 'Quantity', f'{quantity} Keys') if quantity > 1 else "", "",
        receipt_line('5258217809250372293', '🔄', 'Method', method),
    ]
    if api_version:
        lines.append(receipt_line('5807461353799030682', '🌐', 'API', api_version))
    lines += ["", receipt_line('6037249452824072506', '💵', 'Amount', f'₹{float(cost):.2f} INR'),
              receipt_line('5994378914636500516', '💰', 'Remaining balance', f'₹{wallet_inr(user_id):.2f} INR') ,
              receipt_line('5985596818912712352', '📌', 'Status', ('Delivered successfully • ' + ('UPI QR' if payment_source == 'UPI QR' else 'Wallet')) if status == 'SUCCESS' else 'Failed'), ""]
    if status == 'SUCCESS' and key_delivered:
        lines.extend([receipt_line('6005570495603282482', '🔑', 'Delivery', str(key_delivered)[:800]), ""])
    if failure_reason:
        lines.extend([receipt_line('5881702736843511327', '⚠️', 'Reason', str(failure_reason)[:700]), ""])
    lines += [receipt_line('5956561916573782596', '🕒', 'Date', now), "━━━━━━━━━━━━━━━━━━━━"]
    try:
        keyboard = InlineKeyboardMarkup([[InlineKeyboardButton(text="Copy User ID", api_kwargs={"copy_text": {"text": str(user_id)}})]])
        if status == 'SUCCESS' and key_delivered:
            # Telegram's native copy-text button, with no callback handler required.
            keyboard = InlineKeyboardMarkup([[InlineKeyboardButton(
                text="Copy User ID", api_kwargs={"copy_text": {"text": str(user_id)}}
            )], [InlineKeyboardButton(
                text="Copy Key", api_kwargs={"copy_text": {"text": str(key_delivered)[:256]}}
            )]])
        await context.bot.send_message(chat_id=ADMIN_ID, text="\n".join(lines), parse_mode="HTML", reply_markup=keyboard)
    except Exception:
        logging.exception("Failed to send purchase admin notification")


async def send_manual_stock_alert(
    context: ContextTypes.DEFAULT_TYPE, product_name: str, duration: str,
    remaining: int, product_pid: str = ""
):
    if remaining != 2:
        return
    conn = get_db_conn()
    # Claim the alert atomically so concurrent purchase tasks cannot duplicate it.
    with DB_LOCK:
        try:
            conn.execute("BEGIN IMMEDIATE")
            row = conn.execute(
                "SELECT alerted FROM manual_stock_alert_state WHERE product_pid = ? AND duration = ?",
                (str(product_pid), str(duration))
            ).fetchone()
            if row and int(row[0] or 0):
                conn.commit()
                return
            conn.execute("""
                INSERT INTO manual_stock_alert_state(product_pid, duration, alerted, updated_at)
                VALUES (?, ?, 1, CURRENT_TIMESTAMP)
                ON CONFLICT(product_pid, duration)
                DO UPDATE SET alerted = 1, updated_at = CURRENT_TIMESTAMP
            """, (str(product_pid), str(duration)))
            conn.commit()
        except Exception:
            conn.rollback()
            logging.exception("Could not claim manual low-stock alert")
            return
    try:
        await context.bot.send_message(
            chat_id=ADMIN_ID,
            text=(
                "🚨 MANUAL STOCK LOW — RESTOCK NEEDED\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                f"📦 Product: {product_name}\n"
                f"🆔 Product ID: {product_pid or 'N/A'}\n"
                f"⏱️ Plan: {duration or 'N/A'}\n"
                f"🔑 Available keys: {remaining}\n"
                "📥 Please restock this manual product plan.\n"
                "━━━━━━━━━━━━━━━━━━━━"
            )
        )
    except Exception:
        # Permit a later retry if Telegram delivery failed.
        with DB_LOCK:
            conn.execute(
                "UPDATE manual_stock_alert_state SET alerted = 0 WHERE product_pid = ? AND duration = ?",
                (str(product_pid), str(duration))
            )
            conn.commit()
        logging.exception("Failed to send manual stock alert")


def mask_name(name: str) -> str:
    """Public group-safe customer label; never reveal the full customer name."""
    if not name or not str(name).strip():
        return "***"
    clean = str(name).strip()
    # Preserve at most the first character; mask the rest for privacy.
    return clean[0] + "***"


def mask_key(key: str) -> str:
    """Public receipts reveal only the first two characters of a license."""
    value = str(key or '').strip()
    if not value:
        return 'Not available'
    return value[:min(2, len(value))] + '*' * max(6, len(value) - 2)


def masked_delivery_keys(value, quantity=1):
    """Mask individual keys including numbered bulk-delivery lines."""
    entries = [v.strip() for v in str(value or '').splitlines() if v.strip()]
    result = []
    for entry in entries:
        m = re.match(r'^(\d+)[.)]\s*(.+)$', entry)
        result.append((m.group(1) + '. ' if m else '') + mask_key(m.group(2) if m else entry))
    return '\n'.join(result) if result else 'Not available'


async def send_group_selling_log(
    context: ContextTypes.DEFAULT_TYPE, user_id: int, plan_id: int,
    prod_name: str, plan_duration: str, key_delivered: str, cost: float,
    purchase_type: str, order_id: str = "", api_version: str = ""
):
    """Group notifications are disabled; this bot has no group destinations."""
    return None


async def send_group_payment_notification(
    context: ContextTypes.DEFAULT_TYPE, user_id: int, amount: float,
    purpose: str, provider: str, order_id: str = ""
):
    """Group notifications are disabled; this bot has no group destinations."""
    return None


async def send_group_purchase_notification(
    context: ContextTypes.DEFAULT_TYPE, user_id: int, prod_name: str,
    plan_duration: str, key_delivered: str, cost: float, purchase_type: str,
    order_id: str = "", status: str = "SUCCESS", api_version: str = "", quantity: int = 1, total_paid_usdt: float = None
):
    """Group notifications are disabled; this bot has no group destinations."""
    return None


async def send_admin_low_balance_alert(context: ContextTypes.DEFAULT_TYPE, user_id: int, prod_name: str, duration: str, price: float, reason: str, api_version: str = ""):

    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT full_name, username, balance, is_reseller FROM users WHERE user_id = ?", (user_id,))
    u_row = cursor.fetchone()
    full_name = escape_markdown(u_row[0]) if u_row and u_row[0] else "N/A"
    username = f"@{escape_markdown(u_row[1])}" if u_row and u_row[1] else "N/A"
    wallet_balance = u_row[2] if u_row and u_row[2] is not None else 0.0
    acc_type = "🌟 Reseller" if (u_row and u_row[3]) else "👤 User"
    safe_prod_name = escape_markdown(prod_name)
    safe_duration = escape_markdown(duration)
    safe_reason = escape_markdown(reason)
    try:
        await context.bot.send_message(
            chat_id=ADMIN_ID,
            text=(
                f"⚠️ **LOW API BALANCE / ORDER FAILED** ⚠️\n"
                f"━━━━━━━━━━━━━━━━━━━━\n"
                f"👤 **Name:** {full_name}\n"
                f"🏷️ **Username:** {username}\n"
                f"🆔 **User ID:** `{user_id}`\n"
                f"💰 **Wallet Balance:** ₹{wallet_balance:.2f}\n"
                f"🏷️ **Account Type:** {acc_type}\n\n"
                f"📦 **Product:** {safe_prod_name}\n"
                f"⏱️ **Plan:** {safe_duration}\n"
                + (f"🌐 **API:** {api_version}\n" if api_version else "")
                + f"💵 **Price:** ₹{price:.2f}\n\n"
                f"❌ **Reason:** {safe_reason}\n"
                f"━━━━━━━━━━━━━━━━━━━━\n"
                f"👉 Please top up the reseller panel / restock, then ask the user to retry."
            ),
            parse_mode="Markdown"
        )
    except Exception as e:
        logging.error(f"Failed to notify admin of low API balance: {e}")


async def deliver_product_apks(context: ContextTypes.DEFAULT_TYPE, user_id: int, pid: str, prod_name: str):
    if not pid:
        return
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT apk_files, apk_links, apk_video FROM products WHERE pid = ?", (pid,))
    row = cursor.fetchone()
    if not row:
        return

    apk_files_raw = row[0] if row[0] else ""
    apk_links_raw = row[1] if len(row) > 1 and row[1] else ""
    apk_video = row[2] if len(row) > 2 and row[2] else ""

    header_caption = (f"{custom_emoji('5877332341331857066', '📥')} "
                      f"Download Apk From - {html.escape(str(prod_name))}")

    files = []
    for entry in apk_files_raw.split("\n"):
        entry = entry.strip()
        if not entry:
            continue
        parts = entry.split("|||", 1)
        file_id = parts[0]
        file_name = parts[1] if len(parts) > 1 else None
        if file_id:
            files.append((file_id, file_name))

    if files:
        try:
            if len(files) == 1:
                fid, fname = files[0]
                await context.bot.send_document(chat_id=user_id, document=fid, filename=fname, caption=header_caption, parse_mode="HTML")
            else:
                remaining = files
                first_batch = True
                while remaining:
                    chunk = remaining[:10]
                    remaining = remaining[10:]
                    media = []
                    for i, (fid, fname) in enumerate(chunk):
                        if i == 0 and first_batch:
                            media.append(InputMediaDocument(media=fid, filename=fname, caption=header_caption, parse_mode="HTML"))
                        else:
                            media.append(InputMediaDocument(media=fid, filename=fname))
                    await context.bot.send_media_group(chat_id=user_id, media=media)
                    first_batch = False
        except Exception as e:
            logging.error(f"Failed to send apk file(s) to {user_id} for {pid}: {e}")

    links = [l.strip() for l in apk_links_raw.split("\n") if l.strip()]
    if links:
        # Keep each URL exactly as entered: no Markdown backticks or escaping.
        links_text = (f"{custom_emoji('5877332341331857066', '📥')} "
                      f"<b>Download Apk From</b> "
                      f"{custom_emoji('5877332341331857066', '📥')}\n"
                      "━━━━━━━━━━━━━━━━━━━━\n\n")
        for i, link in enumerate(links, 1):
            links_text += (f"{custom_emoji('5987718983728503684', '🔗')} "
                           f"Link {i}:\n{html.escape(link)}\n\n")
        links_text += "━━━━━━━━━━━━━━━━━━━━"
        try:
            await context.bot.send_message(
                chat_id=user_id,
                text=links_text,
                parse_mode="HTML",
                disable_web_page_preview=True
            )
        except Exception as e:
            logging.error(f"Failed to send apk links to {user_id} for {pid}: {e}")

    if apk_video:
        try:
            await context.bot.send_video(chat_id=user_id, video=apk_video, caption=(f"{custom_emoji('5839200986022812209', '🎥')} "
                         f"Setup Video ~ {html.escape(str(prod_name))}"), parse_mode="HTML")
        except Exception as e:
            logging.error(f"Failed to send apk video to {user_id} for {pid}: {e}")


# ============================================================
# CHILD BOT: stock + wallet taken from the MAIN bot
# ============================================================
def _open_main_db():
    c = sqlite3.connect(MAIN_DB_PATH, timeout=30, isolation_level=None)
    c.execute("PRAGMA busy_timeout=30000")
    return c


def _child_main_offer(m, main_plan):
    p = m.execute("SELECT product_pid,duration,COALESCE(is_stock_out,0),COALESCE(price,0),COALESCE(reseller_price,0),COALESCE(variant_id,''),COALESCE(remote_duration,'') FROM plans WHERE id=?",(main_plan,)).fetchone()
    if not p or p[2]: return None
    product = m.execute("SELECT COALESCE(is_maintenance,0),COALESCE(is_stock_out,0),COALESCE(variant_id,'') FROM products WHERE pid=?",(p[0],)).fetchone()
    if not product or product[0] or product[1]: return None
    wholesale = float(p[4] or 0) or float(p[3] or 0)
    if wholesale <= 0: return None
    manual = bool(m.execute("SELECT 1 FROM keys WHERE product_pid=? AND duration=? LIMIT 1",(p[0],p[1])).fetchone())
    settings = dict(m.execute("SELECT key,value FROM settings WHERE key IN ('manual_only_mode','store_api_key')").fetchall())
    variant = str(p[5] or product[2] or '').strip()
    api_ready = settings.get('manual_only_mode','0') != '1' and variant.isdigit() and bool(settings.get('store_api_key'))
    return p, wholesale, manual, api_ready, variant, settings


def child_main_stock_available(plan_id):
    """Check linked main plan, owner wallet and manual/API supply (not child stock)."""
    try:
        row=get_db_conn().execute('SELECT COALESCE(main_plan_id,0) FROM plans WHERE id=?',(plan_id,)).fetchone()
        if not row or not row[0]: return False
        m=_open_main_db()
        try:
            offer=_child_main_offer(m,int(row[0]))
            if not offer: return False
            _, wholesale, manual, api_ready, _, _=offer
            rr=m.execute("SELECT value FROM settings WHERE key='usdt_rate'").fetchone()
            rate=max(.01,float(rr[0])) if rr else 83.
            wallet=m.execute('SELECT COALESCE(usdt_balance,0),COALESCE(balance,0) FROM users WHERE user_id=?',(ADMIN_ID,)).fetchone()
            return bool(wallet and float(wallet[0])*rate+float(wallet[1])+0.005>=wholesale and (manual or api_ready))
        finally: m.close()
    except Exception:
        logging.exception('Child owner wallet / main stock lookup failed')
        return False


def main_catalog_list():
    """[(pid, name, plan_count)] of Main Bot products that can be imported."""
    m = _open_main_db()
    try:
        return m.execute(
            "SELECT p.pid, COALESCE(p.name, p.pid), COUNT(pl.id) FROM products p "
            "JOIN plans pl ON pl.product_pid = p.pid "
            "WHERE COALESCE(pl.reseller_price,0) > 0 OR COALESCE(pl.price,0) > 0 "
            "GROUP BY p.pid ORDER BY COALESCE(p.sort_order,0), p.name"
        ).fetchall()
    finally:
        m.close()


def import_main_products(pids=None):
    """Import a consistent Main Bot catalog snapshot, preserving child prices.

    Existing plan links are repaired; removed/renamed Main plans are not
    silently duplicated. Never imports keys, credentials or customer records.
    """
    wanted = None if pids is None else set(map(str, pids))
    m = _open_main_db()
    try:
        m.execute('BEGIN')  # one WAL snapshot for products and plans
        prods = m.execute("SELECT pid, COALESCE(name,pid), COALESCE(description,''), "
                          "COALESCE(emoji_id,'') FROM products").fetchall()
        plans = m.execute("SELECT id, product_pid, duration, remote_duration, price, reseller_price "
                          "FROM plans ORDER BY id").fetchall()
        m.execute('COMMIT')
    except Exception:
        m.execute('ROLLBACK')
        raise
    finally:
        m.close()
    by_pid = {}
    for plan in plans:
        by_pid.setdefault(str(plan[1]), []).append(plan)
    n_prod = n_plan = 0
    with DB_LOCK:
        conn = get_db_conn()
        try:
            conn.execute('BEGIN IMMEDIATE')
            for pid, name, desc, emoji in prods:
                pid = str(pid)
                if wanted is not None and pid not in wanted:
                    continue
                source_plans = by_pid.get(pid, [])
                if not source_plans:
                    continue
                existing = conn.execute('SELECT 1 FROM products WHERE pid=?', (pid,)).fetchone()
                if not existing:
                    conn.execute('INSERT INTO products (pid,name,description,emoji_id) VALUES (?,?,?,?)',
                                 (pid,name,desc,emoji))
                    n_prod += 1
                else:
                    conn.execute("UPDATE products SET name=?, description=?, "
                                 "emoji_id=CASE WHEN COALESCE(emoji_id,'')='' THEN ? ELSE emoji_id END "
                                 "WHERE pid=?", (name,desc,emoji,pid))
                for main_id, _pid, dur, remote, price, res in source_plans:
                    linked = conn.execute('SELECT id FROM plans WHERE main_plan_id=?', (main_id,)).fetchone()
                    if linked:
                        conn.execute('UPDATE plans SET product_pid=?, duration=?, remote_duration=? WHERE id=?',
                                     (pid,dur,remote,linked[0]))
                        continue
                    # Repair old imports that have the same product and duration but no link.
                    orphan = conn.execute('SELECT id FROM plans WHERE product_pid=? AND duration=? '
                                          'AND COALESCE(main_plan_id,0)=0 ORDER BY id LIMIT 1',
                                          (pid,dur)).fetchone()
                    if orphan:
                        conn.execute('UPDATE plans SET main_plan_id=?, remote_duration=? WHERE id=?',
                                     (main_id,remote,orphan[0]))
                        continue
                    conn.execute('INSERT INTO plans (product_pid,duration,remote_duration,price,reseller_price,main_plan_id) '
                                 'VALUES (?,?,?,?,?,?)', (pid,dur,remote,float(price or 0),
                                 float(res if res is not None else price or 0),main_id))
                    n_plan += 1
            conn.commit()
        except Exception:
            conn.rollback()
            raise
    return n_prod,n_plan


def _child_main_api_buy(variant, main_key, order_id):
    """Use main store's configured provider credentials; never child credentials."""
    if not str(variant).isdigit() or not main_key:
        return False, 'Main store API configuration missing.'
    try:
        response=_get_api_http_session().post(
            f'{API_URL}/generate',
            headers={'Authorization':f'Bearer {main_key}', 'Content-Type':'application/json', 'Accept':'application/json'},
            json={'product_id':int(variant),'quantity':1},
            timeout=(5,35))
        payload=response.json()
        if response.status_code>=400 or not isinstance(payload,dict) or not (payload.get('ok') is True or payload.get('success') is True):
            return False, _api_error_message(payload if isinstance(payload,dict) else None,response.text,response.status_code)
        keys=_extract_api_keys(payload.get('data',payload))
        return (True,keys[0]) if len(keys)==1 else (False,'API response contained no unique key; check provider order before retrying.')
    except Exception as exc:
        return False, f'API request uncertain ({type(exc).__name__}). Check provider before retrying.'


def _child_buy_from_main(user_id, plan_id, prod_name, plan_duration, cost, usdt_cost, order_id):
    """Charge child customer and main-store owner for linked manual/API fulfillment."""
    with DB_LOCK:
        child=get_db_conn()
        link=child.execute('SELECT COALESCE(main_plan_id,0) FROM plans WHERE id=?',(plan_id,)).fetchone()
        if not link or not link[0]:
            return False,'❌ This plan is not linked to the Main Bot. Import the product again.',None
        m=_open_main_db()
        main_open=False; child_open=False
        try:
            m.execute('BEGIN IMMEDIATE');main_open=True
            offer=_child_main_offer(m,int(link[0]))
            if not offer: return False,'❌ Main Bot product or plan is unavailable.',None
            p,wholesale,manual,api_ready,variant,settings=offer
            if not manual and not api_ready:
                return False,'❌ No manual key or configured Main Bot API for this plan.',None
            rr=m.execute("SELECT value FROM settings WHERE key='usdt_rate'").fetchone()
            rate=max(.01,float(rr[0])) if rr else 83.
            owner=m.execute('SELECT COALESCE(usdt_balance,0),COALESCE(balance,0) FROM users WHERE user_id=?',(ADMIN_ID,)).fetchone()
            if not owner or float(owner[0])*rate+float(owner[1])+0.005<wholesale:
                return False,'❌ Seller Main Bot wallet balance is insufficient.',f'⚠️ Add ₹{wholesale:.2f} or more to your Main Bot wallet for {prod_name} ({plan_duration}).'
            child.execute('BEGIN IMMEDIATE');child_open=True
            cb=child.execute('SELECT COALESCE(usdt_balance,0),COALESCE(balance,0) FROM users WHERE user_id=?',(user_id,)).fetchone()
            if not cb or float(cb[0])*usdt_rate()+float(cb[1])+0.005<cost:
                return False,'❌ Customer wallet balance is insufficient.',None
            # Acquire delivery first; if API responds ambiguously, neither wallet is charged.
            if manual:
                keyrow=m.execute('SELECT id,key_value FROM keys WHERE product_pid=? AND duration=? ORDER BY id LIMIT 1',(p[0],p[1])).fetchone()
                if not keyrow: return False,'❌ Main Bot key stock changed. Retry.',None
                key=str(keyrow[1]);source='Main Manual Stock'
            else:
                # Keep the main write lock to serialize concurrent purchases by this owner.
                ok,key=_child_main_api_buy(variant,settings.get('store_api_key',''),order_id)
                if not ok:
                    return False,'❌ Main Bot API purchase failed. No wallet was charged. Contact seller.',f'⚠️ API purchase for {prod_name} ({plan_duration}) failed: {key}'
                source='Main API Purchase'
            # Record provider-generated keys in main stock if the local charge fails.
            try:
                if manual:
                    if m.execute('DELETE FROM keys WHERE id=?',(keyrow[0],)).rowcount!=1: raise RuntimeError('Main stock changed')
                m.execute('UPDATE users SET usdt_balance=ROUND(COALESCE(usdt_balance,0)+COALESCE(balance,0)/?,8),balance=0 WHERE user_id=?',(rate,ADMIN_ID))
                debit=round(wholesale/rate,8)
                m.execute('UPDATE users SET usdt_balance=usdt_balance-? WHERE user_id=? AND usdt_balance+0.0000005>=?',(debit,ADMIN_ID,debit))
                if m.execute('SELECT changes()').fetchone()[0]!=1: raise RuntimeError('Owner wallet changed')
                child.execute('UPDATE users SET usdt_balance=ROUND(COALESCE(usdt_balance,0)+COALESCE(balance,0)/?,8),balance=0 WHERE user_id=?',(usdt_rate(),user_id))
                child.execute('UPDATE users SET usdt_balance=usdt_balance-? WHERE user_id=? AND usdt_balance+0.0000005>=?',(usdt_cost,user_id,usdt_cost))
                if child.execute('SELECT changes()').fetchone()[0]!=1: raise RuntimeError('Customer wallet changed')
                m.execute('INSERT INTO history (user_id,item_name,key_value,price,order_id,purchase_method,paid_usdt) VALUES (?,?,?,?,?,?,?)',(ADMIN_ID,f'[Child Bot {CHILD_BOT_ID}] {prod_name} ({plan_duration})',key,wholesale,f'C{CHILD_BOT_ID}-{order_id}',source,debit))
                child.execute('INSERT INTO history (user_id,item_name,key_value,price,order_id,purchase_method,paid_usdt) VALUES (?,?,?,?,?,?,?)',(user_id,f'{prod_name} ({plan_duration})',key,cost,order_id,source,usdt_cost))
                # Both databases use local SQLite transactions; commit child then main.
                child.commit();child_open=False
                m.commit();main_open=False
                return True,key,None
            except Exception:
                if not manual:
                    # Preserve paid-for provider key in main inventory on local failure.
                    try:
                        m.execute('ROLLBACK');main_open=False
                        m.execute('INSERT INTO keys (product_pid,duration,key_value) VALUES (?,?,?)',(p[0],p[1],key))
                    except Exception: logging.exception('CRITICAL: API key recovery failed: %s',order_id)
                raise
        except Exception:
            logging.exception('Linked child purchase failed')
            return False,'❌ Purchase could not be completed. Contact support with your order details.',None
        finally:
            if child_open:
                try: child.rollback()
                except Exception: pass
            if main_open:
                try: m.rollback()
                except Exception: pass
            m.close()


async def notify_main_about_child_order(user_id, product, duration, key, retail, order_id, method):
    """Send successful linked child purchase to reseller and main owner via main bot."""
    token = os.getenv('MAIN_BOT_NOTIFY_TOKEN', '').strip()
    if not IS_CHILD_BOT or not token:
        return
    from telegram import Bot
    customer = get_db_conn().execute(
        "SELECT COALESCE(full_name,''),COALESCE(username,'') FROM users WHERE user_id=?",
        (user_id,)
    ).fetchone() or ('', '')
    main = _open_main_db()
    try:
        row = main.execute(
            "SELECT price,paid_usdt FROM history WHERE order_id=? ORDER BY id DESC LIMIT 1",
            (f'C{CHILD_BOT_ID}-{order_id}',)
        ).fetchone()
        rate_row = main.execute("SELECT value FROM settings WHERE key='usdt_rate'").fetchone()
        rate = max(.01, float(rate_row[0])) if rate_row else 83.
        bal = main.execute(
            "SELECT COALESCE(usdt_balance,0),COALESCE(balance,0) FROM users WHERE user_id=?",
            (ADMIN_ID,)
        ).fetchone()
        wholesale = float(row[0]) if row else 0.
        remaining = (float(bal[0])*rate+float(bal[1])) if bal else 0.
    finally:
        main.close()
    e = custom_emoji
    msg = (
        f"{e('6181528992118481286','🛍️')} <b>CHILD BOT — ORDER SUCCESSFUL</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{e('6312054057561237130','🤖')} <b>Child Bot:</b> @{html.escape(CHILD_BOT_USERNAME or CHILD_BOT_ID)}\n"
        f"{e('5807868868886009920','👑')} <b>Child Owner ID:</b> <code>{ADMIN_ID}</code>\n\n"
        f"{e('5920344347152224466','👤')} <b>Customer:</b> {html.escape(customer[0] or 'Unknown')}\n"
        f"{e('5994378914636500516','🏷️')} <b>Username:</b> {html.escape('@'+customer[1] if customer[1] else 'N/A')}\n"
        f"{e('5316992572680320646','🆔')} <b>Customer ID:</b> <code>{user_id}</code>\n\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"{e('6181528992118481286','📦')} <b>Product:</b> {html.escape(str(product))}\n"
        f"{e('6183539290216079895','⏱️')} <b>Plan:</b> {html.escape(str(duration))}\n"
        f"{e('6005570495603282482','🔑')} <b>Key:</b> <code>{html.escape(str(key))}</code>\n"
        f"{e('5116648080787112958','💳')} <b>Method:</b> {html.escape(str(method))}\n\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"{e('5987583383021034169','💵')} <b>Customer Paid:</b> ₹{retail:.2f}\n"
        f"{e('5987880246865565644','💰')} <b>Main Wallet Deducted:</b> ₹{wholesale:.2f}\n"
        f"{e('6008104758236156926','👛')} <b>Main Wallet Remaining:</b> ₹{remaining:.2f}\n\n"
        f"{e('5956561916573782596','🧾')} <b>Order ID:</b> <code>{html.escape(str(order_id))}</code>\n"
        f"{e('5985616167740379273','🕒')} <b>Date:</b> {_purchase_time_ist()}\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"{e('5776375003280838798','✅')} <b>Transaction Successful</b>"
    )
    recipients = {int(ADMIN_ID)}
    main_owner = int(os.getenv('MAIN_BOT_OWNER_ID','0') or 0)
    if main_owner:
        recipients.add(main_owner)
    async with Bot(token=token) as bot:
        for recipient in recipients:
            try:
                await bot.send_message(recipient, msg, parse_mode='HTML')
            except Exception:
                logging.exception("Main Bot child order notification failed for %s", recipient)


async def finalize_purchase(context: ContextTypes.DEFAULT_TYPE, user_id: int, plan_id, purchase_type="Manual/Balance", coupon_discount=0):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT product_pid, duration, remote_duration, price, reseller_price, variant_id FROM plans WHERE id = ?", (plan_id,))
    plan = cursor.fetchone()
    if not plan:
        return False, "❌ This plan no longer exists.", "", None, None

    cursor.execute("SELECT name, group_link, COALESCE(is_maintenance, 0), COALESCE(is_stock_out, 0) FROM products WHERE pid = ?", (plan[0],))
    prod_row = cursor.fetchone()
    if prod_row and prod_row[2]:
        return False, "🛠 This product is under maintenance. Please try again later.", "", None, None
    if prod_row and prod_row[3]:
        return False, "🔴 This product is OUT OF STOCK for everyone. Please check back later.", "", None, None
    if not plan_stock_available(plan[0], plan[1], plan_id):
        return False, "❌ Out of stock. No manual key or linked Main Bot stock is available for this plan.", "", None, None
    prod_name = str(prod_row[0] if prod_row else "Unknown Product")
    group_link = ""
    # Plan Variant ID = KPPANEL catalog product_id.
    cursor.execute("SELECT COALESCE(variant_id, '') FROM products WHERE pid = ?", (plan[0],))
    _prod_variant_row = cursor.fetchone()
    api_variant_id = str(plan[5] or "").strip() or str((_prod_variant_row[0] if _prod_variant_row else "") or "").strip()

    cursor.execute("SELECT balance, is_reseller, full_name, username FROM users WHERE user_id = ?", (user_id,))
    bal_row = cursor.fetchone()
    if not bal_row:
        return False, "❌ User account not found. Please send /start and try again.", "", None, None
    balance = float(bal_row[0] or 0.0)
    is_reseller = int(bal_row[1] or 0)
    cost = get_effective_price(user_id, plan_id, plan[3], plan[4], is_reseller, plan[0])
    if coupon_discount:
        cost = round(cost * (1 - float(coupon_discount) / 100), 2)
    if cost < 0:
        return False, "❌ Invalid purchase price. Please contact support.", "", None, None
    # Existing wallets are stored internally as USDT-equivalent credits by legacy
    # migrations. Always spend the same ledger that wallet_inr() displays.
    # Keep the displayed price and purchase receipt strictly INR.
    using_usdt = True
    usdt_cost = round(cost / usdt_rate(), 8)
    wallet_column = 'usdt_balance'
    wallet_cost = usdt_cost
    available_inr = wallet_inr(user_id)
    if available_inr + 0.005 < cost:
        return False, (f"❌ Insufficient wallet balance. Need ₹{cost:.2f}, "
                       f"available ₹{available_inr:.2f}. Please add balance to continue."), "", None, None

    # Prefer manual stock when available. Claim a key and debit the wallet in one
    # SQLite transaction; if there is no manual key, perform the external API call
    # without holding a database transaction open.
    key_delivered = None
    actual_mode = None
    manual_remaining = None
    order_id = _new_order_id()
    with DB_LOCK:
        try:
            conn.execute("BEGIN IMMEDIATE")
            fresh = conn.execute(f"SELECT {wallet_column} FROM users WHERE user_id = ?", (user_id,)).fetchone()
            fresh_balance = float(fresh[0] or 0.0) if fresh else 0.0
            key_data = conn.execute(
                "SELECT id, key_value FROM keys WHERE product_pid = ? AND duration = ? ORDER BY id LIMIT 1",
                (plan[0], plan[1])
            ).fetchone()
            if key_data and round(fresh_balance * (usdt_rate() if using_usdt else 1), 2) >= round(cost, 2):
                key_id, key_delivered = key_data
                deleted = conn.execute("DELETE FROM keys WHERE id = ?", (key_id,)).rowcount
                if deleted != 1:
                    conn.rollback()
                    return False, "⚠️ Stock changed during purchase. Please try again.", "", None, None
                conn.execute(f"UPDATE users SET {wallet_column} = MAX(0, {wallet_column} - ?) WHERE user_id = ? AND {wallet_column} + 0.0000005 >= ?", (wallet_cost, user_id, wallet_cost))
                if conn.execute("SELECT changes()").fetchone()[0] != 1:
                    conn.rollback()
                    return False, "❌ Insufficient balance. Please add balance and try again.", "", None, None
                manual_remaining = int(conn.execute(
                    "SELECT COUNT(*) FROM keys WHERE product_pid = ? AND duration = ?", (plan[0], plan[1])
                ).fetchone()[0] or 0)
                actual_mode = "Manual Key"
                conn.execute(
                    "INSERT INTO history (user_id, item_name, key_value, price, order_id, purchase_method, paid_usdt) VALUES (?, ?, ?, ?, ?, ?, ?)",
                    (user_id, f"{prod_name} ({plan[1]})", str(key_delivered), cost, order_id, "Manual Key Purchase", usdt_cost if using_usdt else 0)
                )
                conn.commit()
            else:
                conn.rollback()
        except Exception:
            conn.rollback()
            logging.exception("Manual purchase transaction failed")
            return False, "❌ Purchase could not be completed safely. No balance was deducted; please try again.", "", None, None

    if actual_mode is None and IS_CHILD_BOT:
        ok_main, main_result, admin_alert = await asyncio.to_thread(
            _child_buy_from_main, user_id, plan_id, prod_name, plan[1], cost, usdt_cost, order_id)
        if admin_alert:
            try:
                await context.bot.send_message(ADMIN_ID, admin_alert)
            except Exception:
                logging.debug("Could not alert child admin", exc_info=True)
        if not ok_main:
            return False, main_result, "", None, None
        key_delivered = main_result
        actual_mode = "Main Stock"

    if actual_mode is None and manual_only_mode():
        return False, "❌ Out of stock. This bot uses manual keys only; please contact support.", "", None, None

    if actual_mode is None:
        product_pid = str(plan[0] or "").strip()
        # KPPANEL is the only purchase API: the plan's Variant ID is its catalog product_id.
        success, api_msg = await call_reseller_api(api_variant_id, 1, order_id)
        api_version = "KPPANEL"
        if not success:
            reason = str(api_msg)
            asyncio.create_task(send_purchase_admin_alert(
                context, user_id, prod_name, plan[1], "", cost, "API Purchase",
                order_id=order_id, balance=balance, status="FAILED", failure_reason=reason,
                api_version=api_version
            ))
            return False, (
                f"{custom_emoji('5774077015388852135', '❌')} <b>Purchase Failed!</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                f"{custom_emoji('6037249452824072506', '📦')} Product: {html.escape(str(prod_name))}\n"
                f"{custom_emoji('5843799474362652262', '⏱️')} Plan: {html.escape(str(plan[1]))}\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                f"{custom_emoji('5987718983728503684', '⚠️')} Your order could not be completed.\n"
                f"{custom_emoji('5774022692642492953', '💰')} Your wallet balance has not been deducted.\n"
                f"{custom_emoji('6039422865189638057', '🎧')} Contact support if the problem persists."
            ), "", None, None

        key_delivered = str(api_msg)
        actual_mode = "API"
        with DB_LOCK:
            try:
                conn.execute("BEGIN IMMEDIATE")
                fresh = conn.execute(f"SELECT {wallet_column} FROM users WHERE user_id = ?", (user_id,)).fetchone()
                fresh_balance = float(fresh[0] or 0.0) if fresh else 0.0
                if round(fresh_balance * usdt_rate(), 2) < round(cost, 2):
                    conn.rollback()
                    # External order has succeeded, so do not claim it failed silently.
                    logging.critical("API order %s succeeded but user %s balance became insufficient before debit", order_id, user_id)
                    asyncio.create_task(send_purchase_admin_alert(
                        context, user_id, prod_name, plan[1], key_delivered, cost, "API Purchase",
                        order_id=order_id, balance=fresh_balance, status="FAILED",
                        failure_reason="API order succeeded but wallet balance changed before debit; manual reconciliation required.",
                        api_version=api_version
                    ))
                    return False, (
                        "⚠️ Your API order was accepted, but your balance changed before payment could be recorded. "
                        "Please contact support immediately and provide order ID " + order_id + "."
                    ), "", None, None
                conn.execute(f"UPDATE users SET {wallet_column} = MAX(0, {wallet_column} - ?) WHERE user_id = ? AND {wallet_column} + 0.0000005 >= ?", (wallet_cost, user_id, wallet_cost))
                if conn.execute("SELECT changes()").fetchone()[0] != 1:
                    conn.rollback()
                    return False, "⚠️ API key generated, but wallet reconciliation is pending. Contact support with order ID " + order_id, "", None, None
                conn.execute(
                    "INSERT INTO history (user_id, item_name, key_value, price, order_id, purchase_method, paid_usdt) VALUES (?, ?, ?, ?, ?, ?, ?)",
                    (user_id, f"{prod_name} ({plan[1]})", key_delivered, cost, order_id, "API Purchase", usdt_cost if using_usdt else 0)
                )
                conn.commit()
            except Exception:
                conn.rollback()
                logging.exception("API purchase database finalization failed for order %s", order_id)
                return False, "⚠️ API order response was received, but recording failed. Contact support with order ID " + order_id, "", None, None

    current_row = conn.execute(f"SELECT {wallet_column} FROM users WHERE user_id = ?", (user_id,)).fetchone()
    remaining_balance = float(current_row[0] or 0.0) if current_row else 0.0
    await process_referral_reward(context, user_id)

    if actual_mode == "Manual Key" and manual_remaining is not None:
        if manual_remaining > 2:
            with DB_LOCK:
                conn.execute(
                    """INSERT INTO manual_stock_alert_state(product_pid, duration, alerted, updated_at)
                       VALUES (?, ?, 0, CURRENT_TIMESTAMP)
                       ON CONFLICT(product_pid, duration)
                       DO UPDATE SET alerted = 0, updated_at = CURRENT_TIMESTAMP""",
                    (str(plan[0]), str(plan[1]))
                )
                conn.commit()
        elif manual_remaining == 2:
            asyncio.create_task(send_manual_stock_alert(
                context, prod_name, plan[1], manual_remaining, str(plan[0])
            ))

    if IS_CHILD_BOT and actual_mode == "Main Stock":
        try:
            await notify_main_about_child_order(
                user_id, prod_name, plan[1], key_delivered, cost, order_id, "Child Wallet"
            )
        except Exception:
            logging.exception("Child order completed but Main Bot notification failed")

    method_label = "API Purchase" if actual_mode == "API" else "Manual Key Purchase"
    if not context.user_data.get('_bulk_consolidating'):
        # Await every destination independently: no lost fire-and-forget tasks
        # when a QR verification handler finishes or the bot is restarted.
        await asyncio.gather(
            send_purchase_admin_alert(
                context, user_id, prod_name, plan[1], key_delivered, cost, method_label,
                order_id=order_id, balance=remaining_balance, status="SUCCESS",
                api_version=(api_version if actual_mode == "API" else ""),
                payment_source="UPI QR" if "upi" in str(purchase_type).lower() or "qr" in str(purchase_type).lower() else "Wallet"
            ),
            send_group_selling_log(
                context, user_id, int(plan_id), prod_name, plan[1], key_delivered, cost,
                method_label, order_id=order_id,
                api_version=(api_version if actual_mode == "API" else "")
            ),
            send_group_purchase_notification(
                context, user_id, prod_name, plan[1], key_delivered, cost, method_label,
                order_id=order_id, status="SUCCESS",
                api_version=(api_version if actual_mode == "API" else "")
            )
        )

    paid_label = f"₹{cost:.2f}"
    balance_label = f"₹{wallet_inr(user_id):.2f}" if using_usdt else f"₹{remaining_balance:.2f}"
    e = receipt_icon
    text = (
        f"{e('5994502837327892086', '🎉')} <b>PURCHASE SUCCESSFUL</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{receipt_line('5776375003280838798', '🧾', 'Order ID', order_id)}\n"
        f"{receipt_line('5879813604068298387', '📦', 'Product', prod_name)}\n"
        f"{receipt_line('5843799474362652262', '⏱️', 'Plan', plan[1])}\n"
        f"{receipt_line('5807461353799030682', '💵', 'Amount Paid', paid_label)}\n"
        f"{receipt_line('6030822047150512346', '💰', 'Remaining Balance', balance_label)}\n\n"
        f"{e('6005570495603282482', '🔑')} <b>YOUR KEY</b>\n"
        f"<code>{html.escape(str(key_delivered))}</code>\n\n"
        f"{receipt_line('5956561916573782596', '🕒', 'Date', _purchase_time_ist())}\n"
        "━━━━━━━━━━━━━━━━━━━━"
    )
    return True, text, group_link, plan[0], prod_name


async def deliver_purchase_result(context: ContextTypes.DEFAULT_TYPE, chat_id: int, text: str, back_btn_txt: str = BTN_TEXT["btn_back"], group_link: str = "", parse_mode: str = None):
    """Send purchase results safely and make the delivered key tap-to-copy in Telegram."""
    import html

    keyboard = []
    if "Insufficient" in str(text) or "insufficient" in str(text).lower():
        keyboard.append([button("💰 Add Balance", "user_add_balance", style="primary")])
    if group_link:
        keyboard.append([url_button("📢 Join Updates", group_link, style="primary")])
    keyboard.append([button(back_btn_txt, "main_menu")])
    markup = InlineKeyboardMarkup(keyboard)

    # Telegram lets users tap a <code> value to copy it. Escape all dynamic text
    # so product names/keys containing special characters cannot break formatting.
    if "<b>PURCHASE SUCCESSFUL</b>" in text or "<b>BULK PURCHASE SUCCESSFUL</b>" in text or "<b>PARTIAL BULK DELIVERY</b>" in text:
        try:
            await context.bot.send_message(chat_id=chat_id, text=text, parse_mode="HTML", reply_markup=markup)
        except Exception:
            logging.exception("Premium purchase receipt failed; using plain text")
            clean = re.sub(r'<tg-emoji[^>]*>(.*?)</tg-emoji>', r'\1', text)
            clean = re.sub(r'<[^>]+>', '', clean)
            await context.bot.send_message(chat_id=chat_id, text=html.unescape(clean), reply_markup=markup)
        return

    if "<b>Purchase Failed!</b>" in text:
        try:
            await context.bot.send_message(chat_id=chat_id, text=text, parse_mode="HTML", reply_markup=markup)
        except Exception:
            logging.exception("Premium purchase failure message send failed")
            clean = re.sub(r'<tg-emoji[^>]*>(.*?)</tg-emoji>', r'\1', text)
            clean = re.sub(r'<[^>]+>', '', clean)
            await context.bot.send_message(chat_id=chat_id, text=html.unescape(clean), reply_markup=markup)
        return

    marker = "🔑 YOUR KEY\n"
    if marker in text:
        before, after = text.split(marker, 1)
        key_line, sep, after_key = after.partition("\n")
        html_text = html.escape(before) + "🔑 YOUR KEY\n"
        html_text += "<code>" + html.escape(key_line) + "</code>"
        if sep:
            html_text += "\n" + html.escape(after_key)
        try:
            await context.bot.send_message(
                chat_id=chat_id,
                text=html_text,
                parse_mode="HTML",
                reply_markup=markup
            )
            return
        except Exception as first_error:
            logging.error(f"Purchase result HTML send failed for user {chat_id}: {first_error}")
            # Plain-text fallback still delivers the completed order result.
            await context.bot.send_message(chat_id=chat_id, text=text, reply_markup=markup)
            return

    try:
        await context.bot.send_message(
            chat_id=chat_id,
            text=text,
            parse_mode=parse_mode,
            reply_markup=markup
        )
    except Exception as first_error:
        logging.error(f"Purchase result formatting/send failed for user {chat_id}: {first_error}")
        await context.bot.send_message(
            chat_id=chat_id,
            text=text.replace("\\", ""),
            reply_markup=markup
        )


def price_return_keyboard(plan_id, reseller=False):
    """Return to the edited plan, not the top-level admin panel."""
    role = "reseller" if reseller else "normal"
    return InlineKeyboardMarkup([
        [button("Edit Same Plan Again", f"return_price_{plan_id}_{role}")],
        [back_button("admin_set_reseller_price" if reseller else "admin_change_price", "All Plans")],
        [back_button("admin_menu_pricing", "Pricing Management")],
    ])


async def show_admin_price_plans(query, reseller=False, page=0):
    """Paginate price choices to avoid Telegram's 100-button keyboard limit."""
    rows = get_db_conn().execute(
        "SELECT p.id, x.name, p.duration, p.price, p.reseller_price "
        "FROM plans p JOIN products x ON x.pid=p.product_pid ORDER BY x.name, p.id"
    ).fetchall()
    rows.sort(key=lambda r: (r[1].casefold(), parse_duration_hours(r[2]), r[0]))
    if not rows:
        await query.edit_message_text("No plans found. Add a product and plan first.",
            reply_markup=InlineKeyboardMarkup([[back_button('admin_menu_pricing')]]))
        return
    size = 30
    pages = (len(rows) + size - 1) // size
    page = max(0, min(page, pages - 1))
    kb = []
    for plan_id, name, duration, normal, reseller_price in rows[page*size:(page+1)*size]:
        price = reseller_price if reseller else normal
        cb = f'set_plan_reseller_{plan_id}' if reseller else f'chg_price_{plan_id}'
        kb.append([button(f'{name[:28]} | {duration[:18]} | ₹{float(price or 0):.2f}', cb)])
    nav = []
    prefix = 'reseller_price_page_' if reseller else 'normal_price_page_'
    if page: nav.append(button('Previous', f'{prefix}{page-1}'))
    if page+1 < pages: nav.append(button('Next', f'{prefix}{page+1}'))
    if nav: kb.append(nav)
    kb.append([back_button('admin_menu_pricing', 'Pricing Management')])
    title = 'SET PLAN RESELLER PRICE' if reseller else 'CHANGE PRODUCT PRICE'
    await query.edit_message_text(f'💲 {title}\n\nAll products / plans — select to change price\nPage {page+1}/{pages} • {len(rows)} plans:',
        reply_markup=InlineKeyboardMarkup(kb))


async def show_price_currency_menu(query, plan_id, reseller=False):
    row = get_db_conn().execute("SELECT p.duration, x.name, p.price, p.usdt_price, p.reseller_price, p.reseller_usdt_price FROM plans p JOIN products x ON x.pid=p.product_pid WHERE p.id=?", (plan_id,)).fetchone()
    if not row:
        await query.answer("Plan not found", show_alert=True)
        return
    role = 'reseller' if reseller else 'normal'
    inr, usdt = (row[4], row[5]) if reseller else (row[2], row[3])
    await query.edit_message_text(f"Change {role.title()} Price\n\nProduct: {row[1]}\nPlan: {row[0]}\nINR: ₹{inr:g}\nUSDT: {usdt:.2f}", reply_markup=InlineKeyboardMarkup([
        [button('Change INR Price', f'price_currency_{plan_id}_{role}_inr')],
        [button('Change USDT Price', f'price_currency_{plan_id}_{role}_usdt')],
        [back_button('admin_set_reseller_price' if reseller else 'admin_change_price', 'Back to Plans')]]))


async def finalize_bulk_purchase(context, user_id, plan_id, quantity, purchase_type, discount=0):
    """One customer receipt and one notification per destination for a bulk order."""
    quantity = max(1, min(20, int(quantity)))
    if quantity == 1:
        context.user_data['usdt_purchase_plan'] = str(plan_id)
        try:
            return await finalize_purchase(context, user_id, plan_id, purchase_type=purchase_type, coupon_discount=discount)
        finally:
            context.user_data.pop('usdt_purchase_plan', None)

    completed = []
    group_link = ''
    pid = prod_name = None
    # Capture the actual successful purchase rows, not an estimated total.
    conn = get_db_conn()
    start_id = conn.execute('SELECT COALESCE(MAX(id),0) FROM history WHERE user_id=?', (user_id,)).fetchone()[0]
    context.user_data['_bulk_consolidating'] = True
    try:
        for index in range(quantity):
            context.user_data['usdt_purchase_plan'] = str(plan_id)
            try:
                ok, result, link, product_id, product_name = await finalize_purchase(
                    context, user_id, plan_id, purchase_type=purchase_type, coupon_discount=discount)
            finally:
                context.user_data.pop('usdt_purchase_plan', None)
            if not ok:
                break
            completed.append(result)
            group_link, pid, prod_name = link, product_id, product_name
    finally:
        context.user_data.pop('_bulk_consolidating', None)
        context.user_data.pop('usdt_purchase_plan', None)

    rows = conn.execute('SELECT order_id,key_value,price,paid_usdt,purchase_method FROM history WHERE user_id=? AND id>? ORDER BY id',
                        (user_id, start_id)).fetchall()
    rows = rows[:len(completed)]
    if not rows:
        return False, result if 'result' in locals() else '❌ Purchase failed.', '', None, None

    delivered = len(rows)
    paid_usdt = sum(float(r[3] or 0) for r in rows)
    paid_inr = sum(float(r[2] or 0) for r in rows)
    remaining = wallet_usdt(user_id)
    plan_row = conn.execute('SELECT duration FROM plans WHERE id=?', (plan_id,)).fetchone()
    duration = str(plan_row[0]) if plan_row else 'N/A'
    bulk_id = rows[0][0] or _new_order_id()
    is_upi = 'upi' in str(purchase_type).lower() or 'qr' in str(purchase_type).lower()
    method = str(rows[0][4] or 'API Purchase')
    keys = [str(r[1]) for r in rows]
    e = receipt_icon
    title = 'BULK PURCHASE SUCCESSFUL' if delivered == quantity else 'PARTIAL BULK DELIVERY'
    receipt = (f"{e('6008104758236156926','✅')} <b>{title}</b>\n"
               '━━━━━━━━━━━━━━━━━━━━\n\n'
               f"{receipt_line('5776375003280838798','🧾','Order ID',bulk_id)}\n"
               f"{receipt_line('5879813604068298387','📦','Product',prod_name)}\n"
               f"{receipt_line('5843799474362652262','⏱️','Plan',duration)}\n"
               f"{receipt_line('6005570495603282482','🔑','Quantity',f'{delivered} Keys')}\n"
               f"{receipt_line('5807461353799030682','💵','Amount Paid',f'₹{paid_inr:.2f} INR' if is_upi else f'₹{paid_inr:.2f} INR')}\n"
               f"{receipt_line('6030822047150512346','💰','Remaining Balance',f'₹{wallet_inr(user_id):.2f} INR')}\n\n"
               f"{e('6005570495603282482','🔑')} <b>YOUR KEYS</b>\n"
               + '\n'.join(f'{i}. <code>{html.escape(key)}</code>' for i,key in enumerate(keys,1))
               + '\n\n' + receipt_line('5956561916573782596','🕒','Date',_purchase_time_ist())
               + '\n━━━━━━━━━━━━━━━━━━━━')
    if delivered < quantity:
        receipt += f'\n⚠️ {quantity-delivered} undelivered key(s) were not charged. Contact support if needed.'

    # One admin message, one private log, and one photo post to the public group.
    # Notifications use the same final total and the same final wallet balance.
    joined_keys = '\n'.join(f'{i}. {key}' for i,key in enumerate(keys,1))
    await send_purchase_admin_alert(context, user_id, prod_name, duration, joined_keys,
                                    paid_inr, method, order_id=bulk_id, balance=remaining,
                                    payment_source='UPI QR' if is_upi else 'Wallet',
                                    quantity=delivered, total_paid_usdt=paid_usdt)
    await send_group_selling_log(context, user_id, int(plan_id), prod_name, duration,
                                 joined_keys, paid_inr, method, order_id=bulk_id)
    await send_group_purchase_notification(context, user_id, prod_name, duration,
                                           joined_keys, paid_inr, method, order_id=bulk_id,
                                           quantity=delivered, total_paid_usdt=paid_usdt)
    return delivered == quantity, receipt, group_link, pid, prod_name


async def show_quantity_selector(query, context, plan_id):
    row = get_db_conn().execute("SELECT p.name,pl.duration,pl.price,pl.reseller_price,pl.product_pid FROM plans pl JOIN products p ON p.pid=pl.product_pid WHERE pl.id=?", (plan_id,)).fetchone()
    if not row:
        await query.answer("Plan unavailable", show_alert=True)
        return
    uid = query.from_user.id
    qty = max(1, min(20, int(context.user_data.get('order_quantity', 1))))
    context.user_data['order_quantity'] = qty
    context.user_data['order_plan_id'] = plan_id
    reseller = bool(get_user(uid)[4])
    unit = get_effective_price(uid, plan_id, row[2], row[3], reseller, row[4])
    coupon = refresh_order_coupon(context, uid)
    discount = float(coupon['discount']) if coupon else 0.0
    final_total = round(round(unit * (1 - discount / 100), 2) * qty, 2)
    wallet = max(0.0, wallet_usdt(uid) * usdt_rate())
    upi_due = round(final_total - wallet, 2) if wallet + 0.005 < final_total else final_total
    e = custom_emoji
    msg = ("━━━━━━━━━━━━━━━━━━━━\n"
           f"{e('5994502837327892086','🛍')} <b>{html.escape(str(row[0]))} — {html.escape(str(row[1]))}</b>\n"
           "━━━━━━━━━━━━━━━━━━━━\n\n"
           f"{e('5879813604068298387','❓')} <b>Choose Quantity:</b> {qty}\n"
           f"{e('5974217466270716579','💲')} Unit Price: ₹{unit:.2f}\n"
           + (f"🎟️ Coupon: {html.escape(str(coupon['code']))} ({discount:g}% OFF)\n" if coupon else "")
           + f"{e('5807461353799030682','💰')} <b>Final Total: ₹{final_total:.2f}</b>\n"
           + f"{e('6008104758236156926','👛')} Wallet Balance: ₹{wallet:.2f}\n"
           + f"{e('5807750375033278838','💳')} UPI India Amount: ₹{upi_due:.2f}\n"
           + binance_amount_line(upi_due)
           + "\n"
           + "Use −/+ to update quantity and payment amount.")
    kb = [
        [InlineKeyboardButton('−', callback_data=f'qty_minus_{plan_id}', api_kwargs={**({'style':'danger'} if button_colors_enabled() else {}), 'icon_custom_emoji_id':'5778527486270770928'}),
         button(str(qty), f'qty_noop_{plan_id}', style='primary'),
         InlineKeyboardButton('+', callback_data=f'qty_plus_{plan_id}', api_kwargs={**({'style':'success'} if button_colors_enabled() else {}), 'icon_custom_emoji_id':'5775937998948404844'})],
        [button(f"UPI India — ₹{upi_due:.2f}", f"order_pay_upi_{plan_id}", style="success")] if upi_due >= 0.01 else [],
        binance_pay_row(plan_id, upi_due),
    ]
    kb = [r for r in kb if r]
    # Direct wallet purchase, no intermediate confirmation screen.
    if wallet + 0.000001 >= final_total:
        kb.append([button(f"Pay Using Balance — ₹{final_total:.2f}", f"wallet_pay_{plan_id}", style="success")])
    kb.extend([
        [button("🎟️ Redeem Coupon", "order_redeem_coupon", style="success")],
        [back_button(f'shop_prod_{row[4]}')]
    ])
    await query.edit_message_text(msg, parse_mode='HTML', reply_markup=InlineKeyboardMarkup(kb))


def deposit_bonus_inr(amount):
    cents = int(round(float(amount) * 100))
    row = get_db_conn().execute("SELECT bonus_cents FROM deposit_bonuses WHERE amount_cents=?", (cents,)).fetchone()
    return round(row[0] / 100, 2) if row else 0.0


async def show_order_summary(query, context, plan_id, prod_name, plan_duration, base_price):
    qty = max(1, min(20, int(context.user_data.get("order_quantity", 1))))
    coupon = refresh_order_coupon(context, query.from_user.id)
    final_price = round(base_price * (1 - coupon['discount'] / 100), 2) if coupon else base_price
    uid = query.from_user.id
    is_reseller = bool(get_user(uid)[4])
    discount_factor = (1 - float(coupon['discount']) / 100) if coupon else 1.0
    final_price = round(final_price * qty, 2)
    usdt_cost = round(final_price / usdt_rate(), 8)
    # Show USD/USDT prices consistently; UPI checkout retains INR amount.
    display_unit = f"₹{base_price:.2f}"
    display_total = f"₹{final_price:.2f}"
    icon = custom_emoji
    text = (
        f"{icon('5956561916573782596', '🧾')} <b>ORDER SUMMARY</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"— {icon('6005570495603282482', '📦')} <b>Product:</b> {html.escape(str(prod_name))}\n"
        f"— {icon('5843799474362652262', '🏷')} <b>Plan:</b> {html.escape(str(plan_duration))}\n"
        f"— {icon('5956561916573782596', '🔢')} <b>Quantity:</b> {qty}\n"
        f"— {icon('5987583383021034169', '💵')} <b>Unit price:</b> {display_unit}\n"
    )
    if coupon:
        text += f"🎟 Coupon: {html.escape(str(coupon['code']))} ({html.escape(str(coupon['discount']))}%)\n"
    text += (
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"{icon('5987583383021034169', '💳')} <b>Final Total:</b> {display_total}\n"
        f"{icon('5778311685638984859', '💼')} <b>Wallet Balance:</b> ₹{wallet_usdt(uid)*usdt_rate():.2f}\n"
        f"<b>UPI India Amount:</b> ₹{(max(0, final_price-wallet_usdt(uid)*usdt_rate()) if wallet_usdt(uid)*usdt_rate()+0.005 < final_price else final_price):.2f}\n"
        + binance_amount_line((max(0, final_price-wallet_usdt(uid)*usdt_rate()) if wallet_usdt(uid)*usdt_rate()+0.005 < final_price else final_price))
        + "\n"
        f"{icon('5879883461711367869', '👇')} <b>Choose your payment method</b>\n"
        "UPI uses your wallet shortfall when balance is insufficient; otherwise it charges the full price. "
        "If you have wallet balance, you can pay instantly with it."
    )
    wallet_available = max(0.0, wallet_usdt(uid) * usdt_rate())
    upi_shortfall_inr = round(final_price - wallet_available, 2) if wallet_available + 0.005 < final_price else final_price
    keyboard = [
        [button(f"💳 UPI India - {fmt_inr_tag(upi_shortfall_inr)}", f"order_pay_upi_{plan_id}", style="success")] if upi_shortfall_inr >= 0.01 else [],
        binance_pay_row(plan_id, upi_shortfall_inr),
        [button(f"💎 Pay With Balance - ₹{final_price:.2f}", f"wallet_pay_{plan_id}", style="success")] if final_price > 0 and wallet_available + 0.005 >= final_price else [],
        [button("🎟️ Redeem Coupon", "order_redeem_coupon", style="success")],
    ]
    keyboard = [row for row in keyboard if row]
    keyboard.append([button(BTN_TEXT["btn_back"], f"qty_back_{plan_id}", style="danger")])
    await query.edit_message_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(keyboard))


async def show_confirm_purchase(query, context, plan_id, prod_name, plan_duration, base_price, balance):
    coupon = context.user_data.get('order_coupon')
    final_price = base_price
    if coupon:
        final_price = round(base_price * (1 - coupon['discount'] / 100), 2)
    after_bal = balance - final_price

    text = (
        f"✅ *CONFIRM YOUR PURCHASE* ✅\n"
        f"━━━━━━━━━━━━━━━━━━━━\n\n"
        f"📦 *Product:* {md_escape(prod_name)}\n"
        f"⏱️ *Duration:* {md_escape(plan_duration)}\n"
        f"💵 *Price:* ₹{fmt_amount(base_price)}\n"
    )
    if coupon:
        text += f"🎟️ *Coupon:* `{coupon['code']}` \\(\\-{fmt_amount(coupon['discount'])}%\\)\n"
    text += (
        f"💳 *Current Balance:* ₹{fmt_amount(balance)}\n"
        f"💰 *Final Total:* ₹{fmt_amount(final_price)}\n"
        f"🧮 *Balance After:* ₹{fmt_amount(after_bal)}\n"
        f"━━━━━━━━━━━━━━━━━━━━\n\n"
        f"⚡ *Instant Delivery* — your key is generated the moment you confirm\\.\n"
        f"🔒 *100% Secure* — nothing is deducted unless delivery succeeds\\.\n\n"
        f"Tap *Confirm Purchase* below to receive your key instantly\\."
    )
    confirm_keyboard = [
        [button("✅ Confirm Purchase", f"confirm_buy_{plan_id}")],
        [button("🎟️ Redeem Coupon", "order_redeem_coupon", style="success")],
        [button("❌ Cancel", "main_menu")]
    ]
    await query.edit_message_text(text, parse_mode="MarkdownV2", reply_markup=InlineKeyboardMarkup(confirm_keyboard))


def plan_stock_available(pid, duration, plan_id=None):
    """Manual stock needs at least two keys; configured API plans remain available."""
    conn = get_db_conn()
    if plan_id is not None:
        stock_row = conn.execute("SELECT COALESCE(is_stock_out,0) FROM plans WHERE id=?", (plan_id,)).fetchone()
        if stock_row and stock_row[0]:
            return False
    # Child bots first use their own manually added keys, then linked Main Bot stock.
    if IS_CHILD_BOT:
        count = conn.execute("SELECT COUNT(*) FROM keys WHERE product_pid=? AND duration=?", (pid, duration)).fetchone()[0]
        return bool(count) or (plan_id is not None and child_main_stock_available(plan_id))
    if plan_id is not None:
        # A plan with an KPPANEL Variant ID does not require local manual keys.
        row = conn.execute("SELECT COALESCE(variant_id,'') FROM plans WHERE id=?", (plan_id,)).fetchone()
        prod = conn.execute("SELECT COALESCE(variant_id,'') FROM products WHERE pid=?", (pid,)).fetchone()
        if (row and str(row[0]).strip()) or (prod and str(prod[0]).strip()):
            return True
    count = conn.execute("SELECT COUNT(*) FROM keys WHERE product_pid=? AND duration=?", (pid, duration)).fetchone()[0]
    if count >= 1:
        return True
    if IS_CHILD_BOT and plan_id is not None:
        return child_main_stock_available(plan_id)
    return False


async def show_product_plans_menu(update: Update, context: ContextTypes.DEFAULT_TYPE, pid: str, user_id: int):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT name, is_maintenance, demo_video, COALESCE(is_stock_out, 0) FROM products WHERE pid = ?", (pid,))
    prod = cursor.fetchone()

    cursor.execute("SELECT is_reseller FROM users WHERE user_id = ?", (user_id,))
    u_row = cursor.fetchone()
    is_reseller = u_row[0] if u_row and u_row[0] is not None else 0

    back_to_products_cb = "user_shop"
    back_to_products_txt = BTN_TEXT["btn_back"]

    if prod and prod[1]:
        text = f"{custom_emoji('5116240346656801621', '🛠')} <b>{html.escape(prod[0])}</b>\n\nThis product is in maintenance now. Please check back later."
        keyboard = [[button(back_to_products_txt, back_to_products_cb, style="danger")]]
        if update.callback_query:
            await update.callback_query.edit_message_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(keyboard))
        else:
            await context.bot.send_message(chat_id=update.effective_chat.id, text=text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(keyboard))
        return

    cursor.execute("SELECT id, duration, price, reseller_price FROM plans WHERE product_pid = ?", (pid,))
    plans = cursor.fetchall()
    plans = sorted(plans, key=lambda p: parse_duration_hours(p[1]))

    if not prod or not plans:
        text = "⚠️ Product/Plans currently unavailable."
        keyboard = [[button(back_to_products_txt, back_to_products_cb)]]
        if update.callback_query:
            await update.callback_query.edit_message_text(text, parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))
        else:
            await context.bot.send_message(chat_id=update.effective_chat.id, text=text, parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))
        return

    # Use the emoji configured for this product in Admin → Set Emoji.
    emoji_row = cursor.execute("SELECT COALESCE(emoji_id, '') FROM products WHERE pid=?", (pid,)).fetchone()
    stored_emoji = str(emoji_row[0] or '').strip() if emoji_row else ''
    # Match the product heading to Extra Features → Product Emojis.
    # Never overwrite the saved per-product emoji when temporarily hiding it.
    if not premium_enabled():
        title_icon = '🛒'
    elif get_setting('hide_product_emojis', '0') == '1':
        title_icon = custom_emoji('6005570495603282482', '🛒')
    elif stored_emoji.startswith('unicode:'):
        title_icon = html.escape(stored_emoji[len('unicode:'):]) or '🛒'
    elif stored_emoji.isdigit():
        title_icon = custom_emoji(stored_emoji, '🛒')
    else:
        title_icon = '🛒'

    keyboard = []
    lines = [
        f"{title_icon} <b>{html.escape(str(prod[0]))}</b>",
        "━━━━━━━━━━━━━━━━━━━━", "",
        f"{custom_emoji('5956561916573782596', '📊')} <b>STOCK &amp; PRICING:</b>",
        "━━━━━━━━━━━━━━━━━━━━", "",
    ]
    for pl in plans:
        available = not bool(prod[3]) and plan_stock_available(pid, pl[1], pl[0])
        # Respect the separately configured normal/reseller prices.
        # INR is read from the matching admin price field, not derived from USDT.
        role_reseller = bool(is_reseller) or is_all_reseller_price()
        configured_inr = float((pl[3] if role_reseller else pl[2]) or 0)
        inr_price = get_effective_price(user_id, pl[0], pl[2], pl[3], bool(is_reseller), pid)
        uc = get_effective_usdt_price(user_id, pl[0], bool(is_reseller), pid)
        original_usdt = plan_usdt(pl[0], role_reseller)
        has_offer = (get_product_offer_percent_for_user(pid, user_id, bool(is_reseller)) > 0
                     or get_global_offer_percent() > 0)
        # Reseller storefront: original (normal) price first, reseller price last.
        # Regular users continue to see their single effective price.
        if role_reseller:
            price_display = f"₹{float(pl[2] or 0):.2f} | ₹{inr_price:.2f}"
        else:
            price_display = f"₹{inr_price:.2f}"
            if has_offer and inr_price < configured_inr:
                price_display += f" | <s>₹{configured_inr:.2f}</s>"
        label = f"{pl[1]} — ₹{inr_price:.2f}"
        keyboard.append([button(label if available else f"{pl[1]} — Unavailable",
                                f"buy_final_{pl[0]}", style="success" if available else "danger")])
        lines.extend([
            f"{custom_emoji('5985596818912712352', '✅') if available else custom_emoji('5985346521103604145', '❌')} <b>{html.escape(str(pl[1]))}</b>",
            f"— {custom_emoji('6005570495603282482', '📦')} Stock: {'In Stock' if available else 'Unavailable'}",
            (f"— {custom_emoji('5987583383021034169', '💰')} Price: {price_display}" if available else "— Temporarily unavailable"), "",
        ])
    lines.extend([f"{custom_emoji('5983399041197675256', '🎯')} <b>SELECT YOUR PLAN:</b>", "━━━━━━━━━━━━━━━━━━━━"])
    if prod[2]:
        keyboard.append([button("Check Gameplay", f"demo_video_{pid}", style="danger")])
    keyboard.append([button(back_to_products_txt, back_to_products_cb)])
    text = "\n".join(lines)

    if update.callback_query:
        await update.callback_query.edit_message_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(keyboard))
    else:
        await context.bot.send_message(chat_id=update.effective_chat.id, text=text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(keyboard))


def reseller_progress(uid):
    """Qualify exclusively by verified eligible deposits, never wallet balance."""
    row = get_db_conn().execute(
        "SELECT COALESCE(total_deposit,0),COALESCE(is_reseller,0) FROM users WHERE user_id=?", (uid,)
    ).fetchone()
    deposited = float(row[0] or 0) if row else 0.0
    required = max(float(get_reseller_price()), 0.01)
    return deposited, required, bool(row[1]) if row else False


def auto_unlock_reseller(uid):
    """Unlock on verified deposit threshold; do not deduct wallet funds."""
    with DB_LOCK:
        progress, threshold, already = reseller_progress(uid)
        if already or (not is_free_reseller() and progress + 0.000001 < threshold):
            return False
        conn = get_db_conn()
        cur = conn.execute(
            "UPDATE users SET is_reseller=1 WHERE user_id=? AND COALESCE(is_reseller,0)=0", (uid,)
        )
        conn.commit()
        return cur.rowcount > 0


async def notify_reseller_admin(context, uid):
    """Notify owner when reseller status is activated, including USDT spending."""
    try:
        conn = get_db_conn()
        row = conn.execute(
            "SELECT full_name, username, COALESCE(total_deposit,0) FROM users WHERE user_id=?",
            (uid,)
        ).fetchone()
        name, username, deposited = row if row else ("User", "", 0.0)
        spent_row = conn.execute(
            "SELECT COALESCE(SUM(CASE WHEN COALESCE(paid_usdt,0)>0 "
            "THEN paid_usdt ELSE COALESCE(price,0)/? END),0) "
            "FROM history WHERE user_id=?", (usdt_rate(), uid)
        ).fetchone()
        spent_usdt = float(spent_row[0] or 0)
        deposited_usdt = float(deposited or 0) / usdt_rate()
        e = custom_emoji
        message = (
            f"{e('5987583383021034169', '💎')} <b>RESELLER UPGRADE SUCCESSFUL</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{e('5920344347152224466', '👤')} <b>User:</b> {html.escape(str(name or 'User'))}\n"
            f"{e('5879841310902324730', '🆔')} <b>ID:</b> <code>{uid}</code>\n"
            f"{e('6183854704024364028', '🔗')} <b>Username:</b> {html.escape('@' + str(username).lstrip('@')) if username else 'N/A'}\n\n"
            f"{e('5116648080787112958', '💰')} <b>Total Deposited:</b> ₹{float(deposited or 0):.2f}\n"
            f"{e('5974217466270716579', '💵')} <b>Deposit Equivalent:</b> ${deposited_usdt:.2f} USDT\n"
            f"{e('6005570495603282482', '🛍')} <b>Total Spent:</b> ${spent_usdt:.2f} USDT\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            f"{e('6008104758236156926', '⚡')} <b>Reseller Activated Successfully!</b>"
        )
        await context.bot.send_message(chat_id=ADMIN_ID, text=message, parse_mode="HTML")
    except Exception:
        logging.exception("Failed to notify admin of reseller upgrade for %s", uid)

async def finalize_reseller_upgrade(context: ContextTypes.DEFAULT_TYPE, user_id: int):
    deposited, required, already = reseller_progress(user_id)
    if already:
        return False, "✅ You are already a reseller!"
    if not is_free_reseller() and deposited + 0.000001 < required:
        return False, f"{custom_emoji('5116648080787112958', '💰')} Add ₹{required-deposited:.2f} more in verified deposits to unlock reseller. No wallet deduction."
    if auto_unlock_reseller(user_id):
        return True, "🎉 Reseller unlocked! Your entire wallet balance is preserved."
    return False, "✅ You are already a reseller!"


def _generate_payment_qr_sync(provider: str, amount: float):
    """AnujBots gateway: return QR, order ID and actual payable amount."""
    provider = str(provider or "").strip().lower()
    if provider not in ("fampay", "paytm"):
        return False, "INVALID_PAYMENT_PROVIDER", None, None
    key = (get_paytm_gateway_api_key() if provider == "paytm" else
           (get_fampay_api_key() or DEFAULT_FAMPAY_API_KEY))
    if not key:
        return False, "PAYMENT_API_KEY_NOT_SET", None, None
    try:
        response = requests.get("https://gateway.anujbots.in/autoqr.php",
                                params={"api_key": key, "amount": f"{amount:.2f}"}, timeout=20)
        response.raise_for_status()
        payload = response.json()
        if str(payload.get("status", "")).lower() != "success":
            logging.error("QR request rejected: %s", str(payload.get("message", "Gateway error"))[:200])
            return False, "PAYMENT_GATEWAY_ERROR", None, None
        data = payload.get("data") or {}
        qr, oid = data.get("qr_url"), data.get("order_id")
        payable = round(float(data.get("amount")), 2)
        if not qr or not oid or payable < round(float(amount), 2):
            raise ValueError("Incomplete or invalid gateway response")
        return True, qr, str(oid), payable
    except Exception:
        logging.exception("AnujBots QR creation failed")
        return False, "PAYMENT_GATEWAY_ERROR", None, None

async def generate_payment_qr(provider: str, amount: float):
    return await asyncio.to_thread(_generate_payment_qr_sync, provider, amount)


def _verify_payment_status_sync(provider: str, order_id: str):
    provider = str(provider or "").strip().lower()
    if provider not in ("fampay", "paytm"):
        return False, 0.0
    key = (get_paytm_gateway_api_key() if provider == "paytm" else
           (get_fampay_api_key() or DEFAULT_FAMPAY_API_KEY))
    if not key:
        return False, 0.0
    try:
        response = requests.get("https://gateway.anujbots.in/autoverify.php",
                                params={"api_key": key, "order_id": order_id}, timeout=15)
        response.raise_for_status()
        payload = response.json()
        data = payload.get("data") if isinstance(payload.get("data"), dict) else {}
        if str(data.get("order_id", "")) != str(order_id):
            return False, 0.0
        if data.get("status", "").upper() != "PAID" or payload.get("status") is not True:
            return False, 0.0
        return True, round(float(data.get("amount", 0)), 2)
    except Exception:
        logging.exception("AnujBots verification failed for order %s", order_id)
        return False, 0.0

async def verify_payment_status(provider: str, order_id: str):
    return await asyncio.to_thread(_verify_payment_status_sync, provider, order_id)


async def poll_payment_status(context: ContextTypes.DEFAULT_TYPE, order_id: str, user_id: int, msg_id: int, purpose: str, pending_plan_id: int, amount_needed: float, provider: str = "fampay"):
    # A recovered task checks the gateway immediately, even when the QR has aged.
    # Never lose a completed payment simply because the process restarted.
    interval = 5
    elapsed = 0
    while True:
        if elapsed:
            await asyncio.sleep(interval)
        elapsed += interval

        conn = get_db_conn()
        cursor = conn.cursor()
        cursor.execute("SELECT status, date FROM payments WHERE order_id = ?", (order_id,))
        p_row = cursor.fetchone()

        if not p_row or p_row[0] != 'PENDING':
            return

        try:
            is_success, amt = await verify_payment_status(provider, order_id)
            if is_success:
                with DB_LOCK:
                    conn = get_db_conn()
                    cursor = conn.cursor()
                    cursor.execute("SELECT amount, status, user_id, usdt_credit FROM payments WHERE order_id=?", (order_id,))
                    payment_row = cursor.fetchone()
                    if not payment_row or payment_row[1] != 'PENDING' or int(payment_row[2]) != user_id:
                        return
                    if amt <= 0 or abs(float(payment_row[0]) - amt) > 0.01:
                        logging.error("Payment amount mismatch: order=%s expected=%s received=%s", order_id, payment_row[0], amt)
                        continue
                    # Keep verification, wallet credit and payment status in one
                    # transaction. A retry must never credit the same QR twice.
                    cursor.execute("SELECT COALESCE(usdt_balance,0) FROM users WHERE user_id=?", (user_id,))
                    previous_wallet_row = cursor.fetchone()
                    previous_wallet_balance = round(float(previous_wallet_row[0] or 0) * usdt_rate(), 2) if previous_wallet_row else 0.0
                    cursor.execute("BEGIN IMMEDIATE")
                    cursor.execute("UPDATE payments SET status='SUCCESS', amount=?, date=datetime('now') WHERE order_id=? AND status='PENDING'", (amt, order_id))
                    if cursor.rowcount != 1:
                        conn.rollback()
                        return
                    bonus_inr = deposit_bonus_inr(amt) if purpose != "plan" else 0.0
                    if purpose.startswith('usdt_balance:'):
                        units = float(purpose.split(':', 1)[1])
                        cursor.execute("UPDATE users SET usdt_balance=ROUND(COALESCE(usdt_balance,0)+?,6), total_deposit=COALESCE(total_deposit,0)+? WHERE user_id=?", (units + bonus_inr / usdt_rate(), amt, user_id))
                    elif purpose == 'plan':
                        # Credit the full verified UPI payment before order settlement.
                        # Existing wallet funds are not used for this checkout.
                        cursor.execute("UPDATE users SET usdt_balance=ROUND(COALESCE(usdt_balance,0)+?,6) WHERE user_id=?", (float(payment_row[3] or 0), user_id))
                    else:
                        cursor.execute("UPDATE users SET usdt_balance=ROUND(COALESCE(usdt_balance,0)+?,6), total_deposit=COALESCE(total_deposit,0)+? WHERE user_id=?", (round((amt + bonus_inr)/usdt_rate(), 6), amt, user_id))
                    if purpose != 'plan':
                        cursor.execute("UPDATE users SET is_reseller=1 WHERE user_id=? AND COALESCE(is_reseller,0)=0 AND COALESCE(total_deposit,0)+0.000001>=?", (user_id, max(get_reseller_price(), 0.01)))
                    cursor.execute("SELECT full_name, username, lang FROM users WHERE user_id = ?", (user_id,))
                    u_info = cursor.fetchone()
                    cursor.execute("SELECT COALESCE(usdt_balance,0) FROM users WHERE user_id=?", (user_id,))
                    after_credit_balance = round(float(cursor.fetchone()[0] or 0) * usdt_rate(), 2)
                    conn.commit()
                # For bot-hosting QR, request token only after a verified gateway credit.
                pending_bot = RB_UPI_PENDING.get(user_id)
                if purpose != 'plan' and pending_bot and abs(float(amt) - pending_bot[1]) <= 0.01 and time.time() >= pending_bot[2]:
                    RB_UPI_PENDING.pop(user_id, None)
                    if _rb_count(user_id) < _reseller_bot_limit():
                        RB_CHECKOUT[user_id] = pending_bot[0]
                        RB_STATES[user_id] = 'token'
                        try:
                            await context.bot.send_message(user_id,
                                f'{_e("ok", "✅")} <b>UPI PAYMENT VERIFIED</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                                f'{_e("money", "💰")} ₹{amt:.2f} credited to your wallet.\n'
                                f'{_e("key", "🔑")} Now send your BotFather token to activate your bot.\n\n'
                                'If your token is invalid, your money stays in your wallet.',
                                parse_mode='HTML', reply_markup=InlineKeyboardMarkup([[ _pbtn('Cancel', 'rb_cancel', 'no', 'danger') ]]))
                        except Exception:
                            logging.exception('Could not prompt for bot token after verified QR')
                # Payment has been committed. Now continue with order delivery.
                full_name = escape_markdown(u_info[0]) if u_info and u_info[0] else "N/A"
                username = f"@{escape_markdown(u_info[1])}" if u_info and u_info[1] else "N/A"

                # Group log is emitted only after gateway verification and DB commit.
                await send_group_payment_notification(
                    context, user_id, amt, purpose, provider, order_id=order_id
                )

                back_btn_txt = BTN_TEXT["btn_back"]

                try:
                    await context.bot.send_message(
                        chat_id=ADMIN_ID,
                        text=(
                            f"{custom_emoji('5116512467194741904','🔔')} <b>Auto-Payment Verified!</b>\n"
                            "━━━━━━━━━━━━━━━━━━━━\n"
                            f"{receipt_line('6030822047150512346','👤','Name',u_info[0] if u_info else 'N/A')}\n\n"
                            f"{receipt_line('6008104758236156926','🏷️','Username',('@'+str(u_info[1])) if u_info and u_info[1] else 'N/A')}\n\n"
                            f"🆔 User ID: <code>{user_id}</code>\n\n"
                            f"{receipt_line('5807461353799030682','💵','Amount Credited',f'₹{amt + bonus_inr:.2f}')}\n\n"
                            f"{receipt_line('5974217466270716579','💼','Previous Wallet Balance',f'₹{previous_wallet_balance:.2f}')}\n\n"
                            f"{receipt_line('5994378914636500516','💰','Updated Wallet Balance',f'₹{after_credit_balance:.2f}')}\n\n"
                            f"{receipt_line('5778335621491723621','🏷️','Purpose', 'Wallet' if purpose.startswith('usdt_balance:') or purpose in ('balance','deposit','add_balance') else ('Product Buy' if purpose == 'plan' else purpose))}\n\n"
                            f"{receipt_line('5985596818912712352','💳','Gateway',provider.upper())}\n\n"
                            f"{receipt_line('5875206779196935950','🆔','Order ID',order_id)}\n"
                            "━━━━━━━━━━━━━━━━━━━━"
                        ),
                        parse_mode="HTML"
                    )
                except Exception:
                    pass

                try:
                    await context.bot.delete_message(chat_id=user_id, message_id=msg_id)
                except Exception:
                    pass

                if purpose == 'plan' and pending_plan_id:
                    # Convert verified UPI receipt to USDT wallet units for consistent purchase settlement.
                    required_usdt = get_effective_usdt_price(user_id, pending_plan_id, bool(get_user(user_id)[4]))
                    if required_usdt <= 0:
                        await context.bot.send_message(chat_id=user_id, text="❌ Price not configured for this plan.")
                        return
                    context.user_data['usdt_purchase_plan'] = str(pending_plan_id)
                    try:
                        success, text, group_link, pid, prod_name = await finalize_bulk_purchase(context, user_id, pending_plan_id, context.user_data.get('pending_upi_quantity', 1), purchase_type="Direct QR / Auto UPI", discount=(context.user_data.get('pending_upi_discount') or 0))
                    finally:
                        context.user_data.pop('usdt_purchase_plan', None)
                    await deliver_purchase_result(context, user_id, text, back_btn_txt, group_link)
                    if success and pid:
                        await deliver_product_apks(context, user_id, pid, prod_name)
                elif purpose == 'reseller':
                    success, text = False, "Reseller unlocks automatically when eligible deposits or admin wallet credits reach the required amount."
                    if success:
                        await notify_reseller_admin(context, user_id)
                    await deliver_purchase_result(context, user_id, text, back_btn_txt, parse_mode="Markdown")
                else:
                    # Payment is verified and wallet credited above. Show actual values.
                    credited = (float(purpose.split(':', 1)[1])
                                if purpose.startswith('usdt_balance:')
                                else round(float(amt) / usdt_rate(), 6))
                    current_wallet = wallet_usdt(user_id)
                    pay_method = "UPI India" if provider in ("fampay", "paytm") else provider.upper()
                    dep_text = (
                        f"{custom_emoji('5776375003280838798', '✅')} <b>PAYMENT SUCCESSFUL</b>\n"
                        "━━━━━━━━━━━━━━━━━━━━\n\n"
                        f"{custom_emoji('5994502837327892086', '💎')} Your deposit has been verified successfully!\n\n"
                        f"{custom_emoji('5974217466270716579', '💰')} Amount Credited: <b>₹{amt + bonus_inr:.2f} INR</b>\n"
                        f"🎁 Deposit Bonus: <b>₹{bonus_inr:.2f}</b>\n"
                        f"{custom_emoji('5879813604068298387', '💼')} Wallet Balance: <b>₹{wallet_inr(user_id):.2f} INR</b>\n"
                        f"{custom_emoji('5116648080787112958', '💵')} Amount Paid: <b>₹{amt:.2f} INR</b>\n\n"
                        f"{custom_emoji('5879841310902324730', '🧾')} Transaction ID: <code>{html.escape(str(order_id))}</code>\n"
                        f"{custom_emoji('6183574246954901047', '💳')} Payment Method: {html.escape(pay_method)}\n\n"
                        "━━━━━━━━━━━━━━━━━━━━\n\n"
                        f"{custom_emoji('6030822047150512346', '⚡')} Your INR wallet has been credited automatically.\n\n"
                        f"{custom_emoji('6008104758236156926', '🎉')} Thank you for your deposit!"
                    )
                    try:
                        await deliver_purchase_result(context, user_id, dep_text, back_btn_txt, parse_mode="HTML")
                    except Exception:
                        logging.exception("Premium emoji deposit receipt failed; sending plain receipt")
                        clean_text = re.sub(r'<tg-emoji[^>]*>(.*?)</tg-emoji>', r'\1', dep_text)
                        clean_text = re.sub(r'</?(?:b|code)>', '', clean_text)
                        await context.bot.send_message(chat_id=user_id, text=clean_text)
                return
        except Exception as e:
            logging.error(f"Polling Exception ({order_id}): {e}")
        # Gateway verification precedes expiration, including after a restart.
        try:
            created = datetime.fromisoformat(str(p_row[1]).replace(" ", "T"))
            if (datetime.utcnow() - created).total_seconds() >= 300:
                break
        except (TypeError, ValueError, OverflowError):
            if elapsed >= 300:
                break

    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("UPDATE payments SET status = 'EXPIRED' WHERE order_id = ? AND status = 'PENDING'", (order_id,))
    did_expire = cursor.rowcount > 0
    conn.commit()

    # Notify only the owner of this still-pending QR. A cancelled QR is marked
    # CANCELLED by its own callback and must never produce a later expiry notice.
    if did_expire:
        try:
            try:
                await context.bot.delete_message(chat_id=user_id, message_id=msg_id)
            except Exception:
                pass
            ce = custom_emoji
            expired_text = (
                f"{ce('5985616167740379273', '⏱️')} <b>DEPOSIT EXPIRED</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                f"├ {ce('6019523512908124649', '🆔')} Order ID: <code>{html.escape(str(order_id))}</code>\n"
                f"├ {ce('5985346521103604145', '❌')} Not paid within 5 minutes\n"
                f"└ {ce('6019523512908124649', '🔒')} QR is no longer valid\n\n"
                f"Tap {ce('5987583383021034169', '💰')} Add Balance to start a new deposit."
            )
            retry_markup = InlineKeyboardMarkup([[button("💰 Add Balance", "user_add_balance")]])
            await context.bot.send_message(chat_id=user_id, text=expired_text, parse_mode="HTML", reply_markup=retry_markup)
        except Exception as e:
            logging.error(f"Failed to send expiry notice to {user_id}: {e}")


async def raise_payment_qr(context: ContextTypes.DEFAULT_TYPE, user_id: int, target_amount: float, current_balance: float, purpose: str, label: str, plan_id=None, item_name: str = None, plan_label: str = None, price: float = None, provider: str = None, wallet_used: float = 0.0, full_total: float = None):
    if is_payment_maintenance():
        return False, "PAYMENT_MAINTENANCE"

    if not provider:
        provider = get_payment_provider()
    if purpose == 'plan':
        # UPI collects the full checkout amount, independently of wallet balance.
        required_usdt = float(target_amount)
        configured_inr = round(max(0.0, float(price or 0)), 2)
        gap_usdt = required_usdt
        deficit = configured_inr
        if deficit <= 0:
            return False, "INVALID_CONFIGURED_INR_PRICE"
    else:
        deficit = round(target_amount - current_balance, 2)
        if deficit <= 0:
            deficit = round(target_amount, 2)

    ok, qr_url_or_err, order_id, payable_amount = await generate_payment_qr(provider, deficit)
    if ok:
        deficit = payable_amount
    if not ok:
        return False, qr_url_or_err

    qr_url = qr_url_or_err

    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute(
        "INSERT OR REPLACE INTO payments (order_id, user_id, amount, status, plan_id, purpose, provider, date) VALUES (?, ?, ?, 'PENDING', ?, ?, ?, datetime('now'))",
        (order_id, user_id, deficit, plan_id, purpose, provider)
    )
    if purpose == 'plan':
        cursor.execute("UPDATE payments SET usdt_credit=? WHERE order_id=?", (gap_usdt, order_id))
        cursor.execute("UPDATE payments SET purchase_wallet_used=? WHERE order_id=?", (round(float(wallet_used), 2), order_id))
    conn.commit()

    ce = custom_emoji
    if purpose == 'plan':
        product_display = html.escape(str(item_name or label or 'Product'))
        plan_display = html.escape(str(plan_label or 'Plan'))
        caption = (
            f"{ce('5123359615727174427','💳')} <b>PAYMENT QR</b> {ce('5123359615727174427','💳')}\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{ce('5985433648810171091','📦')} <b>Product:</b> {product_display}\n"
            f"{ce('5843799474362652262','⏱️')} <b>Plan:</b> {plan_display}\n"
            f"{ce('5807461353799030682','💰')} <b>Final Total:</b> ₹{float(full_total if full_total is not None else deficit):.2f}\n"
            f"{ce('5974217466270716579','💰')} <b>Wallet used for QR:</b> ₹{wallet_used:.2f}\n"
            f"{ce('6008104758236156926','💵')} <b>UPI Amount:</b> ₹{deficit:.2f}\n"
            f"{ce('5807461353799030682','⏳')} <b>Valid For:</b> 5 Minutes\n\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{ce('5931415565955503486','📲')} <b>SCAN &amp; PAY</b>\n"
            "Scan the QR code using any UPI app.\n\n"
            f"{ce('6030822047150512346','⚡')} <b>INSTANT KEY DELIVERY</b>\n"
            f"{ce('6005570495603282482','🔑')} Your key will be delivered automatically after successful payment.\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{ce('5881702736843511327','⚠️')} <b>IMPORTANT NOTICE</b>\n"
            "• Pay the exact amount.\n"
            "• Complete payment within 5 minutes.\n"
            "• Do not pay after QR expiry.\n\n"
            f"{ce('5116512467194741904','🛡️')} <b>AUTO VERIFICATION • FAST DELIVERY</b>"
        )
    else:
        caption = (
            f"{ce('5974217466270716579','💳')} <b>ADD BALANCE TO WALLET</b> {ce('5974217466270716579','💳')}\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{ce('6030822047150512346','💵')} <b>Deposit Amount:</b> ₹{deficit:.2f}\n"
            f"{ce('5843799474362652262','⏱️')} <b>Payment Time:</b> 5 Minutes\n"
            f"{ce('6183574246954901047','🔐')} <b>Payment Method:</b> {'FamPay' if provider == 'fampay' else 'Paytm'} UPI QR\n\n"
            f"{ce('6030848053177486888','📲')} <b>HOW TO COMPLETE PAYMENT</b>\n\n"
            f"{ce('5141109049114232089','1️⃣')} Scan the QR code using any UPI app.\n"
            f"{ce('5140871649091912628','2️⃣')} Pay the exact amount shown above.\n"
            f"{ce('5141399818400170896','3️⃣')} Wait for automatic payment verification.\n\n"
            f"{ce('5884106131822875141','✅')} <b>INSTANT BALANCE CREDIT</b>\n\n"
            f"{ce('5879813604068298387','💰')} Once your payment is successful, the amount will be automatically added to your wallet.\n"
            f"{ce('5776375003280838798','⚡')} No manual confirmation required!\n\n"
            f"{ce('5881702736843511327','⚠️')} <b>IMPORTANT NOTICE</b>\n"
            "• Complete your payment within 5 minutes.\n"
            "• Do not make payments after the QR code expires.\n"
            "• Keep your payment receipt for future reference."
        )
    # Only one payment QR; gateway-switch / QR Issue feature removed.
    keyboard = [[button("🔙 Cancel / Back", f"cancel_qr_{order_id}", style="danger")]]

    try:
        # Send a single QR message. If Telegram cannot fetch the remote image,
        # download it and upload the bytes instead.
        try:
            msg = await context.bot.send_photo(
                chat_id=user_id, photo=qr_url, caption=caption,
                parse_mode="HTML", reply_markup=InlineKeyboardMarkup(keyboard)
            )
        except Exception:
            logging.warning("QR photo initial send failed; retrying with plain caption", exc_info=True)
            plain_caption = re.sub(r'<tg-emoji[^>]*>(.*?)</tg-emoji>', r'\1', caption)
            try:
                msg = await context.bot.send_photo(
                    chat_id=user_id, photo=qr_url, caption=plain_caption,
                    parse_mode="HTML", reply_markup=InlineKeyboardMarkup(keyboard)
                )
            except Exception:
                logging.warning("Telegram remote QR fetch failed; retrying as upload", exc_info=True)
                def download_qr():
                    response = requests.get(qr_url, timeout=15)
                    response.raise_for_status()
                    if not response.headers.get("content-type", "").lower().startswith("image/"):
                        raise ValueError("QR URL did not return an image")
                    if len(response.content) > 8 * 1024 * 1024:
                        raise ValueError("QR image is too large")
                    return response.content
                if isinstance(qr_url, str) and qr_url.startswith("data:image/"):
                    qr_bytes = base64.b64decode(qr_url.split(",", 1)[1])
                else:
                    qr_bytes = await asyncio.to_thread(download_qr)
                msg = await context.bot.send_photo(
                    chat_id=user_id, photo=io.BytesIO(qr_bytes), caption=plain_caption,
                    parse_mode="HTML", reply_markup=InlineKeyboardMarkup(keyboard)
                )
    except Exception as e:
        logging.exception("Failed to send QR photo to %s (order %s)", user_id, order_id)
        try:
            conn2 = get_db_conn()
            cursor2 = conn2.cursor()
            cursor2.execute("UPDATE payments SET status = 'EXPIRED' WHERE order_id = ?", (order_id,))
            conn2.commit()
        except Exception:
            pass
        return False, "QR_SEND_FAILED"

    with DB_LOCK:
        conn = get_db_conn()
        conn.execute("UPDATE payments SET qr_message_id=?, purchase_quantity=?, purchase_discount=? WHERE order_id=?",
                     (msg.message_id, max(1, int(context.user_data.get("pending_upi_quantity", 1))) if purpose == "plan" else 1,
                      float(context.user_data.get("pending_upi_discount") or 0) if purpose == "plan" else 0, order_id))
        conn.commit()
    asyncio.create_task(poll_payment_status(context, order_id, user_id, msg.message_id, purpose, plan_id, deficit, provider))
    return True, order_id


async def create_backup_zip():
    """Create the same consistent ZIP format as scheduled backups."""
    def _build():
        os.makedirs(AUTO_BACKUP_DIR, exist_ok=True)
        stamp = datetime.now(timezone(timedelta(hours=5, minutes=30))).strftime('%Y%m%d_%H%M%S_%f')
        target = os.path.join(AUTO_BACKUP_DIR, f'store_backup_{stamp}.zip')
        snapshot = os.path.join(AUTO_BACKUP_DIR, f'.snapshot_{stamp}.db')
        try:
            with sqlite3.connect(DB_PATH, timeout=30) as source:
                with sqlite3.connect(snapshot) as destination:
                    source.backup(destination)
            with zipfile.ZipFile(target, 'w', zipfile.ZIP_DEFLATED) as archive:
                archive.write(snapshot, arcname=os.path.basename(DB_PATH))
            return target
        finally:
            if os.path.exists(snapshot):
                os.remove(snapshot)
    return await asyncio.to_thread(_build)


# Automatic database backups: three times daily in India Standard Time.
# SQLite online backup API creates a consistent snapshot even while WAL is active.
AUTO_BACKUP_DIR = os.getenv("AUTO_BACKUP_DIR", "auto_backups")
AUTO_BACKUP_KEEP = 30

def auto_backup_enabled():
    return get_setting('auto_backup_enabled', '0') == '1'


def backup_interval_hours():
    try:
        hours = int(get_setting('auto_backup_interval_hours', '24'))
        return hours if hours in (1, 3, 6, 12, 24) else 24
    except (ValueError, TypeError):
        return 24


async def _backup_loop(app):
    """Persistent due-time scheduler; restarts do not postpone a missed backup."""
    while True:
        try:
            hours = backup_interval_hours()
            interval = hours * 3600
            now = time.time()
            try:
                last = float(get_setting('auto_backup_last_success', '0') or 0)
            except (ValueError, TypeError):
                last = 0
            # First installation: deliver a backup immediately, then every interval.
            due = last + interval if last > 0 else now
            if due > now:
                await asyncio.sleep(min(due - now, 60))
                continue
            success = await automatic_backup_job(type('BackupContext', (), {'bot': app.bot})())
            if success:
                set_setting('auto_backup_last_success', str(time.time()))
            else:
                await asyncio.sleep(60)
        except asyncio.CancelledError:
            raise
        except Exception:
            logging.exception('Backup scheduler error; retrying in 60 seconds')
            await asyncio.sleep(60)


def schedule_automatic_backups(app):
    task = app.bot_data.get('_automatic_backup_task')
    if task is not None and not task.done():
        task.cancel()
    if not auto_backup_enabled():
        app.bot_data['_automatic_backup_task'] = None
        return
    app.bot_data['_automatic_backup_task'] = asyncio.get_running_loop().create_task(_backup_loop(app))


async def automatic_backup_job(context: ContextTypes.DEFAULT_TYPE):
    async def _make_backup():
        path = await create_backup_zip()
        backups = sorted(Path(AUTO_BACKUP_DIR).glob('store_backup_*.zip'), reverse=True)
        for old in backups[AUTO_BACKUP_KEEP:]:
            try:
                old.unlink()
            except OSError:
                logging.exception('Could not prune old backup')
        return path

    try:
        path = await _make_backup()
        with open(path, "rb") as backup_file:
            await context.bot.send_document(
                chat_id=ADMIN_ID, document=backup_file,
                filename=os.path.basename(path),
                caption=f"💾 AUTOMATIC BACKUP\n━━━━━━━━━━━━━━━━━━━━\n✅ Scheduled ZIP backup completed.\n🕒 Interval: Every {backup_interval_hours()} hour(s)\n🔐 Keep this file private: it contains bot settings and customer data."
            )
        logging.info("Automatic backup completed: %s", path)
        return True
    except Exception:
        logging.exception("Automatic backup failed")
        try:
            await context.bot.send_message(ADMIN_ID, "❌ Automatic backup failed. Check server logs.")
        except Exception:
            pass
        return False


# ============================================================
# TXT EXPORT BUILDERS
# ============================================================
def build_all_prices_txt():
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("""
        SELECT products.name, plans.duration, plans.price, plans.reseller_price, plans.variant_id
        FROM plans JOIN products ON plans.product_pid = products.pid
    """)
    rows = cursor.fetchall()
    rows = sorted(rows, key=lambda r: (r[0], parse_duration_hours(r[1])))
    now_ist = (datetime.utcnow() + IST_OFFSET).strftime("%d %b %Y, %I:%M %p")
    lines = [
        "ALL PRODUCT PRICES",
        f"Generated: {now_ist} (IST)",
        f"Total Plans: {len(rows)}",
        "=" * 40,
        "",
    ]
    if not rows:
        lines.append("No plans found yet.")
    for pname, dur, price, r_price, variant in rows:
        lines.append(f"Product: {pname}")
        lines.append(f"Plan: {dur}")
        lines.append(f"Normal price: Rs {float(price or 0):.2f}")
        lines.append(f"Reseller price: Rs {float(r_price or 0):.2f}")
        if variant:
            lines.append(f"Variant ID: {variant}")
        lines.append("-" * 40)
    return "\n".join(lines)


def build_keys_stock_txt():
    """Include active inventory and sold keys from purchase history."""
    conn = get_db_conn()
    plans = conn.execute("SELECT p.pid,p.name,pl.duration FROM plans pl JOIN products p ON p.pid=pl.product_pid ORDER BY p.name,pl.duration").fetchall()
    active = conn.execute("SELECT product_pid,duration,key_value FROM keys ORDER BY id").fetchall()
    sold = conn.execute("SELECT item_name,key_value,order_id FROM history WHERE key_value IS NOT NULL AND TRIM(key_value)<>'' ORDER BY id").fetchall()
    lines = ["ALL STORE SHOP BOT — KEY STOCK EXPORT", "Generated: " + datetime.now(timezone(timedelta(hours=5,minutes=30))).strftime('%d %b %Y %I:%M %p IST'), "="*55]
    shown = False
    for pid, name, duration in plans:
        a = [str(key) for product,dur,key in active if product==pid and dur==duration]
        h = [(str(key),str(order or '')) for item,key,order in sold if str(name).lower() in str(item).lower() and str(duration).lower() in str(item).lower()]
        if not a and not h:
            continue
        shown = True
        lines += ["", f"Product - {name}", f"Plan - {duration}", f"ACTIVE: {len(a)} | SOLD: {len(h)}", "-"*45]
        lines += [f"{key} | ACTIVE" for key in a]
        lines += [f"{key} | SOLD" for key,order in h]
    if not shown:
        lines.append("No active or sold keys found.")
    return "\n".join(lines)


def build_user_orders_txt(user_id):
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT full_name, username FROM users WHERE user_id = ?", (user_id,))
    u = cursor.fetchone()
    name = (u[0] if u and u[0] else "N/A")
    uname = (f"@{u[1]}" if u and u[1] else "N/A")
    cursor.execute("SELECT COUNT(*), COALESCE(SUM(price), 0) FROM history WHERE user_id = ?", (user_id,))
    summary = cursor.fetchone()
    total_orders = summary[0] if summary and summary[0] is not None else 0
    total_spend = summary[1] if summary and summary[1] is not None else 0.0

    cursor.execute("SELECT item_name, key_value, price, date, COALESCE(paid_usdt,0) FROM history WHERE user_id = ? ORDER BY id DESC", (user_id,))
    rows = cursor.fetchall()

    lines = [
        "ALL STORE SHOP BOT",
        f"USERNAME: {uname}",
        f"USER ID: {user_id}",
        f"NAME: {name}",
        f"TOTAL ORDERS: {total_orders}",
        f"TOTAL SPEND: Rs {total_spend:.2f}",
        "=" * 40,
        "",
    ]
    if not rows:
        lines.append("No orders found.")
    for i, (item, key, price, date, paid_usdt) in enumerate(rows, 1):
        lines.append(f"Order #{i}")
        lines.append(f"Item: {item}")
        lines.append(f"Key: {key}")
        lines.append(f"INR Amount: Rs {float(price or 0):.2f}")
        lines.append(f"USDT Paid: {float(paid_usdt or 0):.4f} USDT")
        lines.append(f"Date: {to_ist_str(date)} (IST)")
        lines.append("-" * 40)
    return "\n".join(lines)


def build_all_numbers_txt():
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("""
        SELECT user_id, username, full_name, phone_number FROM users
        WHERE is_verified = 1 ORDER BY user_id
    """)
    rows = cursor.fetchall()
    now_ist = (datetime.utcnow() + IST_OFFSET).strftime("%d %b %Y, %I:%M %p")
    lines = [
        "ALL VERIFIED USERS",
        f"Generated: {now_ist} (IST)",
        f"Total Verified: {len(rows)}",
        "=" * 40,
        "",
    ]
    if not rows:
        lines.append("No verified users yet.")
    for i, (uid, uname, fname, phone) in enumerate(rows, 1):
        lines.append(f"#{i}")
        lines.append(f"Username: {('@' + uname) if uname else 'N/A'}")
        lines.append(f"Name: {fname or 'N/A'}")
        lines.append(f"Number: {phone or 'N/A'}")
        lines.append(f"User ID: {uid}")
        lines.append("-" * 40)
    return "\n".join(lines)


def build_ban_list_txt():
    rows = get_all_banned_users()
    now_ist = (datetime.utcnow() + IST_OFFSET).strftime("%d %b %Y, %I:%M %p")
    lines = [
        "BANNED USERS LIST",
        f"Generated: {now_ist} (IST)",
        f"Total Banned: {len(rows)}",
        "=" * 40,
        "",
    ]
    if not rows:
        lines.append("No banned users.")
    for i, (uid, fname, uname, reason) in enumerate(rows, 1):
        lines.append(f"#{i}")
        lines.append(f"User ID: {uid}")
        lines.append(f"Name: {fname or 'N/A'}")
        lines.append(f"Username: @{uname}" if uname else "Username: N/A")
        lines.append(f"Reason: {reason or 'N/A'}")
        lines.append("-" * 40)
    return "\n".join(lines)


# ============================================================
# AI SUPPORT (Google Gemini)
# ============================================================
AI_SYSTEM_PROMPT = (
    "You are the built-in AI Support assistant inside the Admin Panel of a Telegram digital-key "
    "store bot. You are talking to the bot's owner (the admin). Answer ANY question the admin asks - "
    "about this bot's admin panel, Telegram bots, Python, business, payments, marketing, or general "
    "knowledge - like a real, helpful AI assistant. Reply in the same language the admin writes in "
    "(Hindi/Hinglish or English). Be clear and practical; "
    "give short numbered steps when explaining how to do something. Use plain text only (no ** or # "
    "markdown). You cannot see live bot data (users, balances, keys, sales) and must never pretend you "
    "can. Never ask the admin to paste secret keys or tokens into the chat.\n\n"
    "=== KNOWLEDGE ABOUT THIS BOT (use when relevant) ===\n"
    "Admin Panel (open with /admin) main menu has these sections:\n"
    "0) Admin Management: Add Admin (promotes a user to Broadcast-only admin), Remove Admin, "
    "Check Admins (list of owner + broadcast admins). Only the owner (main admin) can add/remove "
    "admins. Broadcast admins can ONLY use the Broadcast feature when they open /admin.\n"
    "1) Manage Product: Add Product (Step 1: product names one per line; Step 2: same number of PIDs one per line, same order), "
    "Remove Product (also deletes its plans and keys), Add Plan (pick product, then durations, normal prices, reseller prices - "
    "each one per line, same order - and finally pick the plan's Variant ID from the API catalog), Remove Plan, Edit Plan Info "
    "(duration name shown to users, Variant ID), Set Plan Variant ID (pick the API catalog product for a plan from a list), Rename Product, Change PID (change a product's internal PID; plans & key stock move "
    "automatically to the new PID — deep links using the old PID stop working), Line Up Products (reorder how products "
    "appear in Shop Now by sending every product's PID, one per line, in the desired top-to-bottom order).\n"
    "2) Keys Management: Add Keys (pick product + duration, paste keys one per line), Remove Keys (delete individual keys), "
    "Check Keys Stock. Purchases use local key stock first; if there is no local key, the bot buys from the reseller API automatically.\n"
    "3) Pricing Management: Change Product Price (normal price of a plan; the screen shows Product, Plan and Current price), "
    "Set Plan Reseller Price (also shows Product, Plan and Current price), Set Upgrade Price "
    "(price for a user to upgrade to Reseller), Set Custom Price (special price for one user ID on one plan), Remove Custom Price, "
    "See All Prices (sends a .txt file listing every Product / Plan / Normal price / Reseller price), Get All Users Offer "
    "(set a sitewide discount % that is applied on top of every user's price on every plan; send 0 to disable it), "
    "Product Offer (set a discount % on ONE product only, for one chosen group: Reseller, Users (non-reseller), "
    "Custom Users (specific user IDs) or All Users; only that group gets the discount on that product; it can be removed any time; "
    "a Custom Price for a user still overrides it).\n"
    "4) Coupon Management: Create Coupon (3 steps: discount %, max users, validity like '24 hours' or '3 days'), View Coupons, "
    "Spin Balance Range (min and max rupees a balance win can give), Spin Coupon Range (min and max discount % of a spin coupon), "
    "Lucky Spin now rolls a REAL Telegram dice: 1-3 = Better luck tomorrow, 4 = balance min, 5 = balance max, 6 = spin coupon. "
    "Users get 1 free spin per 24 hours. Users redeem a coupon on the order screen (Redeem Coupon button); "
    "each user can use a code only once; admin is notified when a coupon is used.\n"
    "5) Balance Management: Add Balance and Remove Balance (send '<user_id> <amount>'; the user gets a notification on add), Check Balance.\n"
    "6) Reseller Management: Add Reseller (user is notified), Remove Reseller, My Resellers list.\n"
    "7) Additional Features: Product Deep Links, Set Product Video (a real Telegram video, sent "
    "as an actual video attachment BEFORE purchase on the plans screen — not a link), "
    "Set APKs on Product (Step 1: real APK file attachments, skippable; Step 2: optional "
    "download link(s), skippable; Step 3: an optional real Telegram video attachment, skippable — NOT a link. When a user buys that "
    "product, all APK files + any links are sent together right after the key, and the video (if set) is delivered separately as a "
    "real video message), Get All Num (sends a .txt file of every verified user: Username, Name, Number, User ID).\n"
    "8) Extra Features: Bot Stats (also shows today's total payment received, with a Check All Payments button for a full list of "
    "today's successful payments — type/provider, name, username, user id, and date+time), Bot Maintenance (whole bot offline for "
    "users; admin can still use it), Maintenance Mode (per-product maintenance), All User Reseller (everyone pays reseller price), "
    "Reseller Menu (show/hide the Upgrade To Reseller button), Ban Management (ban/unban users, check ban list — banned users cannot "
    "use the bot at all).\n"
    "9) Settings: Auto API Setting (the permanent KPPANEL API - the key and the API endpoint are "
    "fixed to api.kppanel.shop/api/v1 and cannot be changed), API Balance (shows the reseller wallet balance), API Catalog "
    "(lists all API products with their IDs and prices), Set AI API Key (set/change the Gemini AI Support key), "
    "Set How To Use Video, Set Support Link (support username).\n"
    "Also on the main panel: Payment Settings (FamPay/Paytm UPI, API keys, switch the single active gateway, Payment Maintenance toggle "
    "that blocks QR payments), Broadcast (send any message to all users), Backup (zip of the whole database), Restore (upload a backup "
    "zip; overwrites everything), AI Support.\n"
    "User side: Shop Now shows all products in one list (in the admin-configured Line Up order) -> product -> plan -> pay with "
    "wallet balance or auto UPI QR (payment auto-verifies within 5 minutes and the key is delivered instantly). There are no "
    "categories. If a Get All Users Offer % is active, it is shown on the plans screen and is automatically applied to every "
    "user's price alongside their normal/reseller/custom price. Refer & Earn gives Rs 1 to the referrer when the referred user "
    "makes a first purchase. Users can open support tickets; the admin replies from the ticket message. "
    "The All Orders screen shows the user's recent activity and has an Export Txt button that sends ALL of that user's orders as a .txt file. "
    "Add Balance simply asks "
    "the user for an amount and generates a QR with whichever payment gateway (FamPay or Paytm) is currently set active by the "
    "admin — there is no gateway choice shown to the user. Product purchases and Reseller Upgrade payments use that same "
    "currently active gateway."
)

AI_HELP_TEXTS = {
    "product": (
        "📦 **Manage Product**\n\n"
        "Admin Panel → Manage Product has: Add Product (Step 1 names, Step 2 PIDs — line by line), "
        "Remove Product, Add Plan (duration, remote code, normal price, reseller price — line by line), "
        "Remove Plan, Edit Plan Info, Rename Product, Change PID, and Line Up Products (reorder the shop list)."
    ),
    "keys": (
        "🔑 **Keys Management**\n\n"
        "Add Keys — choose a product + duration, then send keys line by line.\n"
        "Remove Keys — delete keys one by one.\n"
        "Check Keys Stock — see how many keys each product/duration has."
    ),
    "pricing": (
        "💲 **Pricing Management**\n\n"
        "Change Product Price and Set Plan Reseller Price (both show Product, Plan and Current price), Set Upgrade Price, "
        "Set Custom Price (special price for one user), Remove Custom Price, "
        "See All Prices (sends a .txt file with every plan's Normal & Reseller price), "
        "🎁 Get All Users Offer (a sitewide % discount applied for every user, on top of their normal/reseller price), and "
        "🎯 Product Offer (a % discount on ONE product for Reseller / Users / Custom Users / All Users)."
    ),
    "coupons": (
        "🎟️ **Coupon Management**\n\n"
        "Create Coupon — discount %, max users, validity.\n"
        "View Coupons — all coupons and their usage.\n"
        "Spin Balance Range / Spin Coupon Range / Spin Chances — set the Lucky Spin rewards and odds here."
    ),
    "balance": (
        "💳 **Balance Management**\n\n"
        "Add Balance / Remove Balance — send `<user_id> <amount>`. Check Balance — look up a balance by user ID."
    ),
    "reseller": (
        "👥 **Reseller Management**\n\n"
        "Add Reseller, Remove Reseller, My Resellers. The upgrade price is set in Pricing Management."
    ),
    "additional": (
        "➕ **Additional Features**\n\n"
        "Product Deep Links, Set Product Video (a real video attachment, shown before purchase), "
        "📥 Set APKs on Product (APK files + links delivered together after the key, plus an optional "
        "real video attachment sent separately), and 📱 Get All Num (txt file of all verified users: Username, Name, Number, User ID)."
    ),
    "extra": (
        "✨ **Extra Features**\n\n"
        "Bot Stats (includes today's total payment received + a Check All Payments button showing every payment "
        "received today with type, name, username, user id and date/time), Bot Maintenance, Maintenance Mode "
        "(per product), All User Reseller, Reseller Menu, and 🚫 Ban Management (ban/unban users, check the ban list)."
    ),
    "settings": (
        "⚙️ **Settings**\n\n"
        "Auto API Setting (reseller API key), API Balance, API Catalog, Set AI API Key (Gemini key for AI Support), Set HowToVideo, Set Support Link. "
        "The API URL is fixed, only the key can be changed."
    ),
    "payment": (
        "💠 **Payment Settings**\n\n"
        "FamPay/Paytm UPI + keys, Switch Gateway, Payment Maintenance toggle. Whichever gateway is set active "
        "is used for Add Balance, Product Purchases and Reseller Upgrade — the user is never asked to choose."
    ),
    "backup": (
        "💾 **Backup & Restore**\n\n"
        "Backup — your whole database in a zip. Restore — send the same zip back (current data will be overwritten, so take a backup first)."
    ),
    "apks": (
        "📥 **Set APKs on Product**\n\n"
        "Additional Features → Set APKs on Product → pick a product → "
        "Step 1: send your APK file(s) as attachments, or tap ⏭️ Skip Files → "
        "Step 2: send link(s), or tap ⏭️ Skip Links → "
        "Step 3: send an actual video attachment, or tap ⏭️ Skip Video → saved. On purchase, all files go out, then a message "
        "with any links, and the video (if set) is sent separately as a real video."
    ),
    "payments_report": (
        "🧾 **Check All Payments / Today's Payment Received**\n\n"
        "Extra Features → Bot Stats now shows a 'Today's Payment Received' line (count + total ₹) and a "
        "🧾 Check All Payments button. That screen lists every SUCCESS payment received today with: amount, "
        "Type (FamPay/Paytm), Name, Username, User ID and Time+Date (IST)."
    ),
    "pid": (
        "🆔 **Change PID**\n\n"
        "Manage Product → 🆔 Change PID → pick a product → send the new PID. All of that product's Plans "
        "and local Key stock are moved to the new PID automatically. Any old deep link using the previous "
        "PID will stop working — reshare the new one from Product Deep Links."
    ),
    "lineup": (
        "↕️ **Line Up Products**\n\n"
        "Manage Product → ↕️ Line Up Products → the current top-to-bottom order is shown with each PID → "
        "send every PID again, one per line, in the order you want (top, then any middle ones, then bottom). "
        "Shop Now will then list products in that exact order."
    ),
    "offer": (
        "🎁 **Get All Users Offer**\n\n"
        "Pricing Management → 🎁 Get All Users Offer → send a discount % (e.g. `15`). That % is instantly "
        "applied on top of every user's price (normal or reseller) on every plan, shown to them as a Special "
        "Offer banner on the plans screen. Send `0` to disable it and restore normal pricing. Custom prices "
        "set for a specific user still override this."
    ),
    "prodoffer": (
        "🎯 **Product Offer**\n\n"
        "Pricing Management → 🎯 Product Offer → pick ONE product → choose who gets it: "
        "👑 Reseller, 👤 Users (non-reseller), 🎯 Custom Users or 🌍 All Users → send the discount % (e.g. `5` or `10`). "
        "For Custom Users you then send the User IDs (space/line separated). Only the chosen group sees the discount "
        "on that product. Tap ❌ Remove Offer on the same screen to stop it. A Custom Price for a user still overrides it."
    ),
    "getnum": (
        "📱 **Get All Num**\n\n"
        "Additional Features → 📱 Get All Num → the bot sends a .txt file with every verified user's "
        "Username, Name, Number and User ID."
    ),
    "adminmgmt": (
        "🛡️ **Admin Management**\n\n"
        "Admin Panel → 🛡️ Admin Management has:\n"
        "➕ Add Admin — send a User ID to give that user Broadcast-only access.\n"
        "➖ Remove Admin — pick a broadcast admin to remove.\n"
        "📋 Check Admins — see the owner and all broadcast admins.\n\n"
        "Broadcast admins can only use the Broadcast feature (they see only a Broadcast button when they open /admin). "
        "Only the owner can add/remove admins."
    ),
    "ban": (
        "🚫 **Ban Management**\n\n"
        "Extra Features → 🚫 Ban Management has:\n"
        "🔨 Ban User — send a User ID to ban that user (optionally with a reason).\n"
        "✅ Unban User — send a User ID to unban.\n"
        "📋 Check Ban List — see all banned users.\n"
        "📄 Export Ban List — get a .txt file of all banned users.\n\n"
        "Banned users cannot use the bot at all — they see a 'You are Banned' message when they try. "
        "They are notified when banned/unbanned."
    ),
    "variant": (
        "🆔 **Variant ID**\n\n"
        "Each plan has a Variant ID = the product ID from the API catalog. When there is no local key in stock, "
        "the bot buys exactly that catalog product for the user. Set it from Manage Product → Set Plan Variant ID "
        "(pick from the catalog list) or right after adding a plan."
    ),
}

_AI_WORKING = {"model": None, "auth": None}

_AI_AUTH_STYLES = ["x-goog-api-key", "bearer", "query"]


def _ai_build_request(model, auth, key, payload):
    url = f"{AI_API_BASE}/{model}:generateContent"
    headers = {"Content-Type": "application/json"}
    params = None
    if auth == "x-goog-api-key":
        headers["x-goog-api-key"] = key
    elif auth == "bearer":
        headers["Authorization"] = f"Bearer {key}"
    else:
        params = {"key": key}
    return url, headers, params


def _ask_ai_sync(history):
    key = get_ai_api_key()
    if not key:
        return False, "NO_KEY"

    msgs = list(history[-AI_MAX_HISTORY:])
    while msgs and msgs[0].get("role") != "user":
        msgs.pop(0)
    if not msgs:
        return False, "Empty question"

    contents = []
    for m in msgs:
        role = "model" if m.get("role") == "assistant" else "user"
        contents.append({"role": role, "parts": [{"text": m.get("content", "")}]})

    def make_payload(model):
        gen_cfg = {"maxOutputTokens": 4096, "temperature": 0.7}
        if "2.5" in model:
            gen_cfg["thinkingConfig"] = {"thinkingBudget": 0}
        return {
            "system_instruction": {"parts": [{"text": AI_SYSTEM_PROMPT}]},
            "contents": contents,
            "generationConfig": gen_cfg,
        }

    combos = []
    if _AI_WORKING["model"] and _AI_WORKING["auth"]:
        combos.append((_AI_WORKING["model"], _AI_WORKING["auth"]))
    for model in AI_MODELS:
        for auth in _AI_AUTH_STYLES:
            if (model, auth) not in combos:
                combos.append((model, auth))

    last_err = "Unknown AI error"
    for model, auth in combos:
        payload = make_payload(model)
        url, headers, params = _ai_build_request(model, auth, key, payload)
        try:
            r = requests.post(url, headers=headers, params=params, json=payload, timeout=90)
            data = r.json()
        except Exception as e:
            last_err = f"Request failed: {e}"
            continue

        if r.status_code != 200:
            err = data.get("error", {}) if isinstance(data, dict) else {}
            msg = err.get("message") or f"HTTP {r.status_code}"
            last_err = msg
            if r.status_code == 429:
                return False, "Rate limit / quota reached on this API key. Please wait a minute and try again."
            continue

        try:
            candidates = data.get("candidates", [])
            if not candidates:
                fb = data.get("promptFeedback", {})
                block_reason = fb.get("blockReason")
                if block_reason:
                    return False, f"Blocked by Gemini safety filter: {block_reason}"
                last_err = "Empty AI response"
                continue
            parts = candidates[0].get("content", {}).get("parts", [])
            text = "".join(p.get("text", "") for p in parts if isinstance(p, dict)).strip()
        except Exception as e:
            last_err = f"Failed to parse AI response: {e}"
            continue

        if not text:
            last_err = "Empty AI response"
            continue

        _AI_WORKING["model"] = model
        _AI_WORKING["auth"] = auth
        return True, text

    return False, last_err


async def ask_ai(history):
    return await asyncio.to_thread(_ask_ai_sync, history)


async def send_long_text(message, text, reply_markup=None):
    chunks = [text[i:i + 3900] for i in range(0, len(text), 3900)] or ["(empty)"]
    for i, ch in enumerate(chunks):
        await message.reply_text(ch, reply_markup=reply_markup if i == len(chunks) - 1 else None)


# ============================================================
# PHONE NUMBER VERIFICATION
# ============================================================
VERIFICATION_TEXT = (
    f"{custom_emoji('5983399041197675256','🏪')} <b>ALL STORE SHOP BOT</b>\n\n"
    f"{custom_emoji('5994502837327892086','👋')} Welcome, {{name}}!\n\n"
    "━━━━━━━━━━━━━━━━━━\n"
    f"{custom_emoji('6019523512908124649','🔒')} <b>VERIFICATION REQUIRED</b>\n"
    "━━━━━━━━━━━━━━━━━━\n\n"
    "To start shopping, please verify your phone number.\n\n"
    f"{custom_emoji('5985596818912712352','✅')} <b>Why we need this:</b>\n"
    "• Secure your purchases\n• Deliver keys to you\n• Protect your account\n\n"
    "Tap the button below to share your contact."
)

VERIFICATION_SUCCESS_TEXT = (
    f"{custom_emoji('5172893417717367746','✅')} <b>PHONE VERIFIED SUCCESSFULLY!</b>\n"
    "━━━━━━━━━━━━━━━━━━━━\n\n"
    f"{custom_emoji('6028435952299413210','🔐')} Your phone number has been verified successfully.\n\n"
    f"{custom_emoji('6037397706505195857','🛡️')} Your account is now secure and ready to use.\n\n"
    f"{custom_emoji('5778226250149532337','⚡')} You can now access all store features.\n"
    "━━━━━━━━━━━━━━━━━━━━\n\n"
    f"{custom_emoji('6041731551845159060','🛍️')} Welcome to ALL STORE SHOP BOT!\n\n"
    f"{custom_emoji('5938252440926163756','👇')} Tap the button below to start shopping."
)


def build_verify_keyboard():
    # Telegram ReplyKeyboardButton does not support style or custom emoji IDs.
    return ReplyKeyboardMarkup(
        [[KeyboardButton("🔐 Verify Phone Number", request_contact=True)]],
        resize_keyboard=True, one_time_keyboard=True
    )


async def send_verification_prompt(update: Update, context: ContextTypes.DEFAULT_TYPE, name: str):
    text = VERIFICATION_TEXT.format(name=html.escape(name or "User"))
    keyboard = build_verify_keyboard()
    if update.message:
        await update.message.reply_text(text, reply_markup=keyboard, parse_mode="HTML")
    elif update.callback_query:
        try:
            await update.callback_query.answer("⚠️ Please verify your phone number first.", show_alert=True)
        except Exception:
            pass
        await context.bot.send_message(chat_id=update.callback_query.from_user.id, text=text, reply_markup=keyboard, parse_mode="HTML")
    else:
        chat_id = update.effective_chat.id if update.effective_chat else None
        if chat_id:
            await context.bot.send_message(chat_id=chat_id, text=text, reply_markup=keyboard, parse_mode="HTML")


async def notify_admin_verification(context: ContextTypes.DEFAULT_TYPE, user_id: int, username: str, full_name: str, phone: str):
    now = datetime.now(timezone(timedelta(hours=5, minutes=30)))
    e = custom_emoji
    msg = (
        f"{e('5938252440926163756','✅')} <b>NEW USER VERIFIED!</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{e('6037397706505195857','👤')} <b>User Information</b>\n\n"
        f"{e('6247031650018927149','🆔')} User ID: <code>{user_id}</code>\n"
        f"{e('5807461353799030682','👋')} Name: {html.escape(full_name or 'N/A')}\n"
        f"{e('5778335621491723621','🔗')} Username: {html.escape('@'+username if username else 'N/A')}\n"
        f"{e('5172893417717367746','📱')} Phone Number: {html.escape(phone or 'N/A')}\n\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{e('6028435952299413210','🔐')} Verification Status: SUCCESSFUL\n"
        f"{e('5778226250149532337','📅')} Date: {now:%d %b %Y}\n"
        f"{e('5116240346656801621','⏰')} Time: {now:%I:%M %p} IST\n\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{e('4916086774649848789','✅')} New user successfully verified!"
    )
    # Keep the existing direct admin notification.
    try:
        await context.bot.send_message(chat_id=ADMIN_ID, text=msg, parse_mode="HTML")
    except Exception as e:
        logging.error(f"Failed to notify admin of verification: {e}")
    # Also send a verification audit log to the configured private log group.
    # Group notifications have been removed; the direct admin alert above remains.


async def handle_contact(update: Update, context: ContextTypes.DEFAULT_TYPE):
    message = update.message
    contact = message.contact if message else None
    if not contact:
        return

    user_info = update.effective_user

    # Check if user is banned
    user_row = get_user(user_info.id, user_info.username, user_info.full_name)
    if is_user_banned(user_row):
        await send_banned_notice(update)
        return

    if contact.user_id != user_info.id:
        await message.reply_text(
            "❌ Please share your OWN contact using the button below — not someone else's.",
            reply_markup=build_verify_keyboard()
        )
        return

    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT is_verified FROM users WHERE user_id = ?", (user_info.id,))
    row = cursor.fetchone()
    already_verified = bool(row and row[0])

    phone = (contact.phone_number or "").strip()
    if phone and not phone.startswith("+"):
        phone = f"+{phone}"

    cursor.execute(
        "UPDATE users SET phone_number = ?, is_verified = 1, verified_at = CASE WHEN is_verified = 0 THEN CURRENT_TIMESTAMP ELSE verified_at END WHERE user_id = ?",
        (phone, user_info.id)
    )
    conn.commit()

    await message.reply_text(VERIFICATION_SUCCESS_TEXT, reply_markup=ReplyKeyboardRemove(), parse_mode="HTML")

    if not already_verified:
        await notify_admin_verification(context, user_info.id, user_info.username, user_info.full_name, phone)

    pending_pid = context.user_data.pop('pending_product_deep_link', None)
    if pending_pid:
        await open_deep_link_product(update, context, pending_pid, user_info.id)
    else:
        await start(update, context)


# ============================================================
# START & MAIN MENU
# ============================================================
def bot_creation_visibility():
    """Owner-configured audience: all, user, reseller, off."""
    value = get_setting('create_bot_visibility', 'all')
    return value if value in ('all', 'user', 'reseller', 'off') else 'all'


def can_see_create_bot(is_reseller):
    mode = bot_creation_visibility()
    return not IS_CHILD_BOT and _reseller_bots_enabled() and (mode == 'all' or (mode == 'reseller' and is_reseller) or (mode == 'user' and not is_reseller))


def build_main_menu_keyboard(is_reseller=False, user_id=None):
    """Build the user menu with deliberate Telegram button styles and paired rows.

    Main action rows: Shop (primary), Profile + Add Balance (success),
    Orders + Referral (primary), Lucky Spin + How To Use (success), Support (danger).
    Utility actions and reseller controls remain available in their own rows.
    """
    keyboard = [
        [button(BTN_TEXT["btn_shop"], "user_shop", style="primary")],
        [button(BTN_TEXT["btn_profile"], "user_profile", style="success"),
         button(BTN_TEXT["btn_add_bal"], "user_add_balance", style="success")],
        [button(BTN_TEXT["btn_history"], "user_history", style="primary"),
         button(BTN_TEXT["btn_refer"], "user_refer_earn", style="primary")],
        [button(BTN_TEXT["btn_spin"], "user_lucky_spin", style="success"),
         button(BTN_TEXT["btn_how"], "user_how_to_use", style="success")],
        [button(BTN_TEXT["btn_top_buyers"], "user_top_buyers", style="success")],
        *([[url_button("Check Proofs", PAYMENT_PROOFS_LINK, style="primary")]] if PAYMENT_PROOFS_LINK else []),
        *([[button("Dashboard" if is_reseller else "Get Reseller",
                "user_reseller_dashboard" if is_reseller else "user_upgrade_reseller", style="success"),
         button(BTN_TEXT["btn_support"], "user_support", style="primary")]] if is_reseller_enabled() else
         [[button(BTN_TEXT["btn_support"], "user_support", style="primary")]]),
    ]
    # Final user-menu action: separate, primary-coloured bot creation.
    if can_see_create_bot(is_reseller):
        keyboard.append([_pbtn('Create My Shop Bot', 'rb_new', 'create_bot_menu', 'primary')])
    elif not IS_CHILD_BOT and user_id is not None and _rb_count(user_id) > 0:
        # Creation is OFF: hide Create, but existing owners can still manage/renew their bot.
        keyboard.append([_pbtn('📂 My Bots', 'rb_home', 'box', 'success')])
    # Child bot: the Admin Panel button is the very last button, shown only to that bot's admin ID.
    if IS_CHILD_BOT and user_id is not None and int(user_id) == int(ADMIN_ID):
        keyboard.append([button("⚙️ Admin Panel", "admin_main_panel", style="danger")])
    return keyboard


async def send_welcome_video(context, uid, caption, keyboard):
    """Send text-only welcome; keep the existing call sites compatible."""
    await context.bot.send_message(
        chat_id=uid, text=caption, parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(keyboard),
    )

async def open_deep_link_product(update, context, pid, user_id):
    """Open a product directly from /start prod_PID, including fresh chats."""
    pid = str(pid or "").strip()
    chat = update.effective_chat
    if not chat:
        return
    # Validate before showing loading indicators; stale links fail gracefully.
    product = get_db_conn().execute("SELECT 1 FROM products WHERE pid=?", (pid,)).fetchone()
    if not product:
        await context.bot.send_message(chat.id, "⚠️ This product link is no longer available. Choose a product below.",
            reply_markup=InlineKeyboardMarkup([[button("Shop Now", "user_shop", style="primary")]]))
        return
    loader = None
    try:
        loader = await context.bot.send_message(chat.id, "📦 Loading Product...")
        # Product menus support message updates and callback updates; /start has a message.
        await show_product_plans_menu(update, context, pid, user_id)
    except Exception:
        logging.exception("Product deep link failed for PID %r", pid)
        await context.bot.send_message(chat.id, "⚠️ Unable to open this product right now. Please try Shop Now.",
            reply_markup=InlineKeyboardMarkup([[button("Shop Now", "user_shop", style="primary")]]))
    finally:
        if loader:
            try:
                await loader.delete()
            except Exception:
                pass


async def start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user_info = update.effective_user

    # Check if user is banned
    user_row = get_user(user_info.id, user_info.username, user_info.full_name)
    if is_user_banned(user_row) and user_info.id != ADMIN_ID:
        await send_banned_notice(update)
        return

    if is_bot_maintenance() and user_info.id != ADMIN_ID and not is_any_admin(user_info.id):
        await send_maintenance_notice(update)
        return

    referrer_id = 0
    product_deep_link = None
    if context.args and len(context.args) > 0:
        arg = context.args[0]
        if arg.startswith("ref_"):
            try:
                referrer_id = int(arg.replace("ref_", ""))
            except ValueError:
                pass
        elif arg.startswith("prod_"):
            product_deep_link = arg[len("prod_"):]

    user_data = get_user(user_info.id, user_info.username, user_info.full_name, referrer_id)

    if False:  # Phone verification disabled
        if product_deep_link:
            context.user_data['pending_product_deep_link'] = product_deep_link
        await send_verification_prompt(update, context, user_info.first_name)
        return

    if product_deep_link:
        await open_deep_link_product(update, context, product_deep_link, user_info.id)
        return

    is_reseller_flag = bool(user_data[4]) if len(user_data) > 4 and user_data[4] else False
    keyboard = build_main_menu_keyboard(is_reseller_flag, user_info.id)
    welcome_msg = build_welcome_text(
        user_info.first_name or "User",
        (user_data[3] if len(user_data) > 3 and user_data[3] is not None else 0.0),
        user_data[0]
    )

    if update.message:
        intro = None
        try:
            intro = await context.bot.send_message(
                chat_id=user_info.id,
                text=f"{custom_emoji('5994502837327892086', '👋')} Welcome",
                parse_mode="HTML",
            )
            await asyncio.sleep(0.1)
        finally:
            if intro is not None:
                try:
                    await intro.delete()
                except Exception:
                    logging.debug("Could not delete temporary welcome message")
        # Show the full welcome menu first. Only then remove the user's /start.
        # If sending the menu fails, keep /start available for retry.
        await send_welcome_video(context, user_info.id, welcome_msg, keyboard)
        try:
            await update.message.delete()
        except Exception:
            logging.debug("Could not delete /start command", exc_info=True)
    else:
        await send_welcome_video(context, user_info.id, welcome_msg, keyboard)


# ============================================================
# LUCKY SPIN — rolling animation
# ============================================================
# ---- Lucky Spin (real Telegram dice) ----
SPIN_DICE_EMOJI = "🎲"          # use "🎰" for a slot machine instead (then rewrite the faces below)
SPIN_DICE_WAIT = 4              # seconds to wait for the dice animation before showing the result
SPIN_TITLE = f"{custom_emoji('5436223446092634865','🎰')} <b>LUCKY SPIN</b>\n━━━━━━━━━━━━━━━━━━━━"
SPIN_LOSS_FACES = (1, 2, 3, 4, 5)     # dice 1-3 = Better luck tomorrow
SPIN_MIN_FACE = 6               # dice 4 = Spin Balance Range MIN amount
                                # dice 5 = Spin Balance Range MAX amount
SPIN_COUPON_FACE = 7            # dice 6 = coupon (Spin Coupon Range %)
SPIN_IN_PROGRESS = set()

SPIN_REEL_SYMBOLS = ["🍒", "🍋", "🍊", "🍇", "🔔", "💎", "7️⃣", "⭐", "🍀", "🎲"]


async def animate_spin_reels(query, total_seconds: float = 4.0, interval: float = 0.4):
    steps = max(1, int(total_seconds / interval))
    for _ in range(steps):
        reel = "  ".join(random.choice(SPIN_REEL_SYMBOLS) for _ in range(3))
        try:
            await query.edit_message_text(
                f"🎰 ━━ LUCKY SPIN ━━ 🎰\n\n"
                f"{reel}\n\n"
                f"🍀 Spinning..."
            )
        except Exception:
            pass
        await asyncio.sleep(interval)



async def edit_user_screen(query, text, markup, parse_mode=None):
    """Keep navigation to one message, including transitions from photo to text."""
    from telegram.error import BadRequest
    plain = re.sub(r'<tg-emoji[^>]*>(.*?)</tg-emoji>', r'\1', text)
    rows = [[InlineKeyboardButton(text=b.text, callback_data=b.callback_data, url=b.url)
             for b in row] for row in markup.inline_keyboard] if markup else []
    safe_markup = InlineKeyboardMarkup(rows) if rows else None
    is_media = bool(query.message.photo or query.message.video or query.message.animation)
    if is_media:
        # Delete at most once. Retrying deletion after a send error caused lost screens.
        try:
            await query.message.delete()
        except BadRequest as exc:
            logging.warning('Could not delete media screen: %s', exc)
        for candidate, mode, keyboard in ((text, parse_mode, markup),
                                          (plain, parse_mode, safe_markup),
                                          (re.sub(r'<[^>]+>', '', plain), None, safe_markup)):
            try:
                return await query.message.chat.send_message(candidate, parse_mode=mode, reply_markup=keyboard)
            except BadRequest as exc:
                logging.warning('Media screen send fallback: %s', exc)
        return await query.message.chat.send_message(re.sub(r'<[^>]+>', '', plain), reply_markup=safe_markup)
    for candidate, mode, keyboard in ((text, parse_mode, markup),
                                      (plain, parse_mode, safe_markup),
                                      (re.sub(r'<[^>]+>', '', plain), None, safe_markup)):
        try:
            return await query.edit_message_text(candidate, parse_mode=mode, reply_markup=keyboard)
        except BadRequest as exc:
            if 'not modified' in str(exc).lower():
                return
            logging.warning('Screen edit fallback: %s', exc)
    return await query.message.reply_text(re.sub(r'<[^>]+>', '', plain), reply_markup=safe_markup)


async def user_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    data = query.data
    user_id = query.from_user.id

    # Gameplay videos have no separate Back button. When the user uses the
    # existing plan/product navigation, remove videos sent from that screen.
    pending_videos = context.user_data.get("gameplay_video_messages", [])
    if pending_videos and not data.startswith("demo_video_"):
        context.user_data.pop("gameplay_video_messages", None)
        for chat_id, message_id in pending_videos:
            try:
                await context.bot.delete_message(chat_id=chat_id, message_id=message_id)
            except (BadRequest, Forbidden):
                pass  # Already deleted, inaccessible, or past Telegram delete limit.
            except Exception:
                logging.exception("Unable to remove gameplay video message")

    # Check if user is banned
    user_row = get_user(user_id, query.from_user.username, query.from_user.full_name)
    if is_user_banned(user_row) and user_id != ADMIN_ID:
        await send_banned_notice(update)
        return

    if is_bot_maintenance() and user_id != ADMIN_ID and not is_any_admin(user_id):
        await send_maintenance_notice(update)
        return

    user = get_user(user_id, query.from_user.username, query.from_user.full_name)
    back_btn_txt = BTN_TEXT["btn_back"]

    if False:  # Phone verification disabled
        await send_verification_prompt(update, context, query.from_user.first_name)
        return

    if data == "main_menu":
        await query.answer()
        context.user_data['state'] = None
        # Edit the existing message in place instead of deleting and sending another.
        user_now = get_user(user_id)
        text = build_welcome_text(query.from_user.first_name or "User", 0, user_id)
        markup = InlineKeyboardMarkup(build_main_menu_keyboard(bool(user_now[4]), user_id))
        await edit_user_screen(query, text, markup, parse_mode="HTML")

    elif data in ("user_top_buyers", "user_top_buyers_refresh"):
        await query.answer()
        month_start, month_end, month_label = top_buyers_month_window()
        conn = get_db_conn()
        # Owner and all sub-admins are excluded from ranking and prizes.
        eligible = "h.user_id != ? AND h.user_id NOT IN (SELECT user_id FROM admins)"
        leaders = conn.execute(f"""
            SELECT h.user_id,
                   COALESCE(NULLIF(u.full_name,''), NULLIF(u.username,''), 'Buyer') AS buyer_name,
                   COALESCE(u.is_reseller, 0) AS is_reseller,
                   COUNT(*) AS orders, COALESCE(SUM(h.price),0) AS spent
            FROM history h JOIN users u ON u.user_id=h.user_id
            WHERE datetime(h.date, '+330 minutes') >= ?
              AND datetime(h.date, '+330 minutes') < ? AND {eligible}
            GROUP BY h.user_id
            ORDER BY spent DESC, orders DESC, h.user_id ASC
            LIMIT 3
        """, (month_start, month_end, ADMIN_ID)).fetchall()
        rank_rows = conn.execute(f"""
            SELECT h.user_id, COUNT(*) AS orders, COALESCE(SUM(h.price),0) AS spent
            FROM history h
            WHERE datetime(h.date, '+330 minutes') >= ?
              AND datetime(h.date, '+330 minutes') < ? AND {eligible}
            GROUP BY h.user_id ORDER BY spent DESC, orders DESC, h.user_id ASC
        """, (month_start, month_end, ADMIN_ID)).fetchall()
        my_rank = next(((i, r[1], r[2]) for i, r in enumerate(rank_rows, 1)
                        if r[0] == user_id), None)
        e = custom_emoji
        lines = [f"{e('5409008750893734809','🏆')} <b>MONTHLY TOP BUYERS</b>",
                 "━━━━━━━━━━━━━━━━━━━━",
                 f"{e('6181608260034896629','📅')} <b>{html.escape(month_label)} (IST)</b>",
                 f"{e('6145428434785936135','🎁')} #1 Buyer wins ₹10 after month end",
                 f"{e('6194983823281756616','🔄')} Rankings reset on the 1st", ""]
        if not leaders:
            lines.append("No completed purchases this month yet.")
        for idx, (uid, name, is_reseller, count, spent) in enumerate(leaders, 1):
            medal = {1: e('6145464229043381034', '🥇'), 2: e('6183854931657630038', '🥈'), 3: e('6145269241823110350', '🥉')}[idx]
            account_type = 'Reseller' if is_reseller else 'User'
            lines.extend([
                f"{medal} <b>{html.escape(str(name)[:60])}</b>",
                f"{e('6183988466485831052','💎')} {account_type}",
                f"{e('5310278924616356636','📦')} Total Orders: {count} | {e('6178984906895400412','💰')} ₹{float(spent):,.2f}", ""
            ])
        lines.append("━━━━━━━━━━━━━━━━━━━━")
        if not is_any_admin(user_id):
            lines.append("👤 <b>Your Ranking</b>")
            own_name = html.escape(query.from_user.full_name or 'Buyer')
            own_type = 'Reseller' if user[4] else 'User'
            lines.append(f"{own_name} | {e('6183988466485831052','💎')} {own_type}")
            if my_rank:
                lines.append(f"#{my_rank[0]} | {e('5310278924616356636','📦')} {my_rank[1]} orders | {e('6178984906895400412','💰')} ₹{float(my_rank[2]):,.2f}")
            else:
                lines.append("Unranked — make your first purchase!")
        markup = InlineKeyboardMarkup([
            [button('Refresh', 'user_top_buyers_refresh', style='primary')],
            [button('Back', 'main_menu', style='danger')]
        ])
        await edit_user_screen(query, "\n".join(lines), markup, parse_mode='HTML')

    elif data.startswith("verify_qr_"):
        order_id = data[len("verify_qr_"):]
        row = get_db_conn().execute(
            "SELECT status, provider FROM payments WHERE order_id=? AND user_id=?",
            (order_id, user_id)).fetchone()
        if not row:
            await query.answer("Order not found.", show_alert=True)
        elif row[0] == 'SUCCESS':
            await query.answer("Payment already verified.", show_alert=True)
        elif row[0] != 'PENDING':
            await query.answer("This QR is no longer active.", show_alert=True)
        else:
            await query.answer("Checking payment status...")
            verified, paid_amount = await verify_payment_status(row[1], order_id)
            expected = get_db_conn().execute("SELECT amount FROM payments WHERE order_id=?", (order_id,)).fetchone()
            if verified and expected and paid_amount > 0 and abs(float(expected[0]) - paid_amount) <= 0.01:
                # Existing polling worker performs the only wallet-credit transaction.
                # Do not credit here; it would risk double-crediting the same order.
                await query.message.reply_text("✅ Payment detected. Your wallet will update automatically shortly.")
            else:
                await query.message.reply_text("⏳ Payment not confirmed yet. Please wait and try Verify Payment again.")

    elif data == "cancel_qr" or data.startswith("cancel_qr_"):
        await query.answer("Payment cancelled.")
        context.user_data['state'] = None
        if data.startswith("cancel_qr_"):
            cancelled_order_id = data[len("cancel_qr_"):]
            conn = get_db_conn()
            conn.execute(
                "UPDATE payments SET status = 'CANCELLED' WHERE order_id = ? AND user_id = ? AND status = 'PENDING'",
                (cancelled_order_id, user_id)
            )
            conn.commit()
        user_now = get_user(user_id)
        await edit_user_screen(query, build_welcome_text(query.from_user.first_name or "User", 0, user_id),
                               InlineKeyboardMarkup(build_main_menu_keyboard(bool(user_now[4]), user_id)), parse_mode="HTML")

    elif data == "user_get_files":
        await query.answer()
        conn = get_db_conn()
        rows = conn.execute(
            "SELECT pid, name, apk_files, apk_links, apk_video FROM products ORDER BY sort_order, name"
        ).fetchall()
        available = []
        for row in rows:
            pid, name, files_raw, links_raw, video = row
            if (files_raw or '').strip() or (links_raw or '').strip() or (video or '').strip():
                available.append((pid, name))
        if not available:
            await query.message.reply_text("📂 No product files are available yet.")
            return
        keyboard = [[button(f"📦 {name}", f"getfiles_prod_{pid}")] for pid, name in available]
        keyboard.append([button("🔙 Back to Menu", "main_menu")])
        try:
            await query.edit_message_text("📂 **GET FILES**\n\nChoose a product to view its downloads:", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))
        except Exception:
            await query.message.reply_text("📂 GET FILES — Choose a product:", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("getfiles_prod_"):
        pid = data[len("getfiles_prod_"):]
        conn = get_db_conn()
        row = conn.execute(
            "SELECT name, apk_files, apk_links, apk_video FROM products WHERE pid = ?", (pid,)
        ).fetchone()
        if not row:
            await query.answer("Product not found.", show_alert=True)
            return
        prod_name, files_raw, links_raw, video_id = row
        files = []
        for entry in (files_raw or "").splitlines():
            entry = entry.strip()
            if not entry:
                continue
            parts = entry.split("|||", 1)
            if parts[0].strip():
                files.append((parts[0].strip(), parts[1].strip() if len(parts) > 1 else f"file_{len(files)+1}.apk"))
        links = [line.strip() for line in (links_raw or "").splitlines() if line.strip()]
        if not files and not links and not video_id:
            await query.answer("Files not available.", show_alert=True)
            return

        keyboard = []
        # One inline download button per configured APK, preserving the admin's order.
        for index, (_file_id, filename) in enumerate(files):
            keyboard.append([button(f"⬇️ Download - {filename[:45]}", f"getfiles_file_{pid}_{index}")])
        # Every configured link gets its own direct URL button, also in saved order.
        for index, link in enumerate(links, 1):
            keyboard.append([url_button("🔗 Click Here" if len(links) == 1 else f"🔗 Click Here - Link {index}", link)])
        # Setup video is sent only when the user explicitly taps this button.
        if video_id:
            keyboard.append([button("🎥 Setup Video", f"getfiles_video_{pid}")])
        keyboard.append([button("🔙 Back to Products", "user_get_files"), button("🏠 Main Menu", "main_menu")])
        await query.answer()
        await query.edit_message_text(
            f"📦 {prod_name}\n━━━━━━━━━━━━━━━━━━━━\n"
            "Choose a file to download, open a link, or tap Setup Video.",
            reply_markup=InlineKeyboardMarkup(keyboard)
        )

    elif data.startswith("getfiles_video_"):
        pid = data[len("getfiles_video_"):]
        conn = get_db_conn()
        row = conn.execute(
            "SELECT name, apk_video FROM products WHERE pid = ?", (pid,)
        ).fetchone()
        if not row:
            await query.answer("Product not found.", show_alert=True)
            return
        prod_name, video_id = row
        if not video_id:
            await query.answer("Setup video is not available for this product.", show_alert=True)
            return
        await query.answer("Sending setup video…")
        try:
            await context.bot.send_video(
                chat_id=user_id, video=video_id,
                caption=(f"{custom_emoji('5839200986022812209', '🎥')} "
                         f"Setup Video ~ {html.escape(str(prod_name))}"), parse_mode="HTML"
            )
        except Exception as exc:
            logging.exception("Get Files setup video failed for %s/%s", user_id, pid)
            await context.bot.send_message(
                chat_id=user_id,
                text="❌ Could not send the setup video. Please contact support."
            )

    elif data.startswith("getfiles_file_"):
        # Format: getfiles_file_<product_pid>_<zero-based-file-index>
        payload = data[len("getfiles_file_"):]
        try:
            pid, index_text = payload.rsplit("_", 1)
            file_index = int(index_text)
        except (ValueError, TypeError):
            await query.answer("Invalid download button. Open Get Files again.", show_alert=True)
            return
        conn = get_db_conn()
        row = conn.execute("SELECT name, apk_files FROM products WHERE pid = ?", (pid,)).fetchone()
        if not row:
            await query.answer("Product not found.", show_alert=True)
            return
        files = []
        for entry in (row[1] or "").splitlines():
            entry = entry.strip()
            if not entry:
                continue
            parts = entry.split("|||", 1)
            if parts[0].strip():
                files.append((parts[0].strip(), parts[1].strip() if len(parts) > 1 else f"file_{len(files)+1}.apk"))
        if file_index < 0 or file_index >= len(files):
            await query.answer("This file is no longer available.", show_alert=True)
            return
        file_id, filename = files[file_index]
        await query.answer("Sending file…")
        try:
            await context.bot.send_document(
                chat_id=user_id, document=file_id, filename=filename,
                caption=f"📥 Download - {filename}\n📦 Product: {row[0]}"
            )
        except Exception as exc:
            logging.exception("Failed to send Get Files document")
            await context.bot.send_message(chat_id=user_id, text=f"❌ Could not send {filename}. Please contact support.")

    elif data.startswith("getfiles_download_"):
        # Backward-compatible handler for old buttons/deep links.
        pid = data[len("getfiles_download_"):]
        conn = get_db_conn()
        row = conn.execute("SELECT name FROM products WHERE pid = ?", (pid,)).fetchone()
        if not row:
            await query.answer("Product not found.", show_alert=True)
            return
        await query.answer("Opening downloads…")
        await query.edit_message_text(
            f"📦 {row[0]}\nOpen Get Files again to view the individual download buttons.",
            reply_markup=InlineKeyboardMarkup([[button("🔙 Get Files", "user_get_files"), button("🏠 Main Menu", "main_menu")]])
        )

    elif data.startswith("demo_video_"):
        pid = data.split("demo_video_", 1)[1]
        row = get_db_conn().execute("SELECT name, demo_video FROM products WHERE pid=?", (pid,)).fetchone()
        if not row or not row[1]:
            await query.answer("Video not available.", show_alert=True)
            return
        video_ref = str(row[1]).strip()
        await query.answer()
        sent_video = None
        if video_ref.startswith("https://t.me/") or video_ref.startswith("http://t.me/"):
            sent_video = await context.bot.send_message(
                chat_id=user_id,
                text=f"{custom_emoji('5116414868357907335', '🎥')} Gameplay Video ~ {html.escape(str(row[0]))}\n\nTap below to watch on Telegram.",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([[url_button("▶ Watch Gameplay Video", video_ref, style="primary")]])
            )
        else:
            try:
                sent_video = await context.bot.send_video(chat_id=user_id, video=video_ref, caption=f"{custom_emoji('5116414868357907335', '🎥')} Gameplay Video ~ {html.escape(str(row[0]))}", parse_mode="HTML")
            except Exception:
                try:
                    sent_video = await context.bot.send_document(chat_id=user_id, document=video_ref, caption=f"{custom_emoji('5116414868357907335', '🎥')} Gameplay Video ~ {html.escape(str(row[0]))}", parse_mode="HTML")
                except Exception:
                    logging.exception("Gameplay video send failed for %s", pid)
                    await context.bot.send_message(chat_id=user_id, text="Video unavailable. Ask admin to set a valid Telegram video link.")

        if sent_video is not None:
            context.user_data.setdefault("gameplay_video_messages", []).append(
                (sent_video.chat_id, sent_video.message_id)
            )

    elif data == "user_profile":
        await query.answer()
        conn = get_db_conn()
        uid = user_id
        ce = custom_emoji
        em = lambda eid, icon: ce(eid, icon)
        esc = lambda v: html.escape(str(v if v is not None else ''))
        joined_row = conn.execute("SELECT verified_at FROM users WHERE user_id=?", (uid,)).fetchone()
        joined = to_ist_str(joined_row[0]) if joined_row and joined_row[0] else "Not recorded"
        orders, spent_inr, spent_usdt = conn.execute(
            "SELECT COUNT(*), COALESCE(SUM(price),0), COALESCE(SUM(paid_usdt),0) FROM history WHERE user_id=?", (uid,)
        ).fetchone()
        deposits_inr, deposits_usdt = conn.execute(
            "SELECT COALESCE(SUM(amount),0), COALESCE(SUM(usdt_credit),0) FROM payments WHERE user_id=? AND status='SUCCESS' AND (purpose='balance' OR purpose IS NULL)", (uid,)
        ).fetchone()
        spent = float(spent_usdt or 0) or float(spent_inr or 0) / usdt_rate()
        deposited = float(deposits_usdt or 0) or float(deposits_inr or 0) / usdt_rate()
        balance = wallet_usdt(uid)
        name = esc(user[2] or user[1] or 'User')
        country = 'IN'  # Default country; Telegram does not provide a verified country field.
        text = (
            f"{em('5920344347152224466','👤')} <b>MY PROFILE</b>\n━━━━━━━━━━━━━━━━━━━━\n"
            f"— {em('6247031650018927149','🆔')} ID: <code>{uid}</code>\n"
            f"— {em('6019523512908124649','📛')} Name: {name}\n"
            f"— {em('5879501875341955281','🌐')} Country: {country}\n"
            f"— {em('5807461353799030682','💼')} Balance: ₹{wallet_inr(uid):.2f}\n"
            f"— {em('6030822047150512346','🎁')} Ref Balance: ₹0.00\n"
            f"— {em('6005570495603282482','📦')} Orders: {orders}\n"
            f"— {em('5987583383021034169','💎')} Lifetime spent: ₹{spent_inr:.2f}\n"
            f"— {em('5877307202888273539','📥')} Total deposited: ₹{deposits_inr:.2f}\n"
            f"— {em('5985616167740379273','📅')} Joined: {esc(joined)} IST\n\n"
            + (f"{em('5807461353799030682','⭐')} Reseller · discounted prices unlocked" if user[4] else 'Standard account')
        )
        kb = InlineKeyboardMarkup([
            [button(BTN_TEXT['btn_add_bal'], 'user_add_balance'), button('My Keys', 'user_history')],
            [button("🎟️ Redeem Coupon", "profile_redeem_coupon", style="success")],
            [button(back_btn_txt, 'main_menu')]
        ])
        # Profile photo is shown as the caption of the same profile screen when available.
        try:
            photos = await context.bot.get_user_profile_photos(uid, limit=1)
            if photos.total_count and photos.photos:
                from telegram import InputMediaPhoto
                photo_id = photos.photos[0][-1].file_id
                try:
                    await query.edit_message_media(InputMediaPhoto(media=photo_id, caption=text, parse_mode='HTML'), reply_markup=kb)
                except Exception:
                    try: await query.message.delete()
                    except Exception: pass
                    await context.bot.send_photo(chat_id=uid, photo=photo_id, caption=text, parse_mode='HTML', reply_markup=kb)
            else:
                await edit_user_screen(query, text, kb, parse_mode='HTML')
        except Exception:
            logging.exception('Profile photo unavailable; displaying text profile')
            await edit_user_screen(query, text, kb, parse_mode='HTML')

    elif data in ("user_add_balance", "reseller_add_deposit"):
        await query.answer()
        if data == "reseller_add_deposit":
            context.user_data["deposit_from_reseller"] = True
        else:
            context.user_data.pop("deposit_from_reseller", None)
        context.user_data['state'] = None
        options = [10, 20, 50, 100, 200, 500]
        keyboard = zigzag_rows([(f"₹{x}", f"deposit_inr_{x}") for x in options])
        keyboard += [[button("✍️ Custom Amount (INR)", "deposit_custom")]]
        if binance_available():
            keyboard.append([binance_button("Pay With Binance", "deposit_binance", style="primary")])
        keyboard += [[button(back_btn_txt, "user_upgrade_reseller" if context.user_data.get("deposit_from_reseller") else "main_menu")]]
        text = (f"{custom_emoji('5987880246865565644','💳')} <b>ADD BALANCE</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n\n"
                f"{custom_emoji('6195196922379115661','🇮🇳')} UPI India Payment\n"
                f"{custom_emoji('6008104758236156926','✅')} Select an amount or enter a custom amount below.")
        await edit_user_screen(query, text, InlineKeyboardMarkup(keyboard), parse_mode='HTML')

    elif data.startswith("deposit_inr_"):
        await query.answer()
        amount = round(float(data.rsplit('_', 1)[1]), 2)
        context.user_data['deposit_amount'] = amount
        context.user_data['state'] = None
        kb = InlineKeyboardMarkup([
            [button("🔵 Auto UPI Deposit", "deposit_method_auto", style="primary")],
            [button("🟢 Manual Deposit", "deposit_method_manual", style="success")],
            [button("🔙 Back", "user_add_balance", style="danger")]
        ])
        await edit_user_screen(query,
            f"{custom_emoji('5987583383021034169','💰')} <b>DEPOSIT AMOUNT: ₹{amount:.2f}</b>\n\n"
            "Choose your preferred payment method.",
            kb, parse_mode="HTML")

    elif data == "deposit_method_auto":
        await query.answer()
        amount = float(context.user_data.get('deposit_amount') or 0)
        if amount < 1:
            await query.answer("Please choose the amount again.", show_alert=True)
            return
        if get_setting('deposit_mode', 'auto').lower() == 'manual':
            await query.answer("Auto UPI is currently disabled. Please choose Manual Deposit.", show_alert=True)
            return
        progress_msg = await context.bot.send_message(chat_id=user_id,
            text=f"{custom_emoji('5116414868357907335','💳')} Generating Auto UPI QR for ₹{amount:.2f}...", parse_mode='HTML')
        try:
            ok, info = await raise_payment_qr(context, user_id, amount, 0, purpose='balance', label='INR Wallet Deposit')
        except Exception:
            logging.exception("Auto deposit QR generation failed for %s", user_id)
            ok, info = False, "PAYMENT_GATEWAY_ERROR"
        if not ok:
            await context.bot.send_message(chat_id=user_id,
                text=f"{custom_emoji('5881702736843511327','⚠️')} <b>Auto UPI is temporarily unavailable.</b>\n\n"
                     "Please try Manual Deposit or contact support.",
                parse_mode='HTML',
                reply_markup=InlineKeyboardMarkup([[button("🟢 Manual Deposit", "deposit_method_manual", style="success")]]))
        try:
            await progress_msg.delete()
        except Exception:
            pass

    elif data == "deposit_method_manual":
        await query.answer()
        for k in ('manual_checkout_plan_id','manual_checkout_quantity','manual_checkout_discount','manual_checkout_coupon_code','manual_checkout_purpose'):
            context.user_data.pop(k, None)
        amount = float(context.user_data.get('deposit_amount') or 0)
        qr_id = get_setting('manual_deposit_qr', '').strip()
        if amount < 1:
            await query.answer("Please choose an amount again.", show_alert=True)
            return
        if not qr_id:
            await context.bot.send_message(user_id,
                "⚠️ Manual payment QR is not configured yet. Please use Auto UPI or contact admin.",
                reply_markup=InlineKeyboardMarkup([[button("🔵 Auto UPI Deposit", "deposit_method_auto", style="primary")]]))
            return
        caption = (
            f"{custom_emoji('5974217466270716579','💳')} <b>MANUAL DEPOSIT</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{custom_emoji('6030822047150512346','💵')} <b>Amount to Pay:</b> ₹{amount:.2f}\n\n"
            f"{custom_emoji('5211001739116821449','1️⃣')} Scan this QR and pay the exact amount.\n"
            f"{custom_emoji('6201692742586738060','2️⃣')} Take a clear payment screenshot.\n"
            f"{custom_emoji('6201923889136672650','3️⃣')} Upload the screenshot here in this bot.\n\n"
            f"{custom_emoji('5933624480520736900','🇬🇧')} <b>ENGLISH INSTRUCTIONS</b>\n\n"
            f"{custom_emoji('5211001739116821449','1️⃣')} Scan the QR and pay the exact amount.\n"
            f"{custom_emoji('6201692742586738060','2️⃣')} Take a clear payment screenshot.\n"
            f"{custom_emoji('6201923889136672650','3️⃣')} Upload the screenshot in this bot.\n\n"
            f"{custom_emoji('6145295789015964970','🇮🇳')} <b>हिंदी निर्देश</b>\n\n"
            f"{custom_emoji('5211001739116821449','1️⃣')} QR स्कैन करके सही अमाउंट पे करें।\n"
            f"{custom_emoji('6201692742586738060','2️⃣')} पेमेंट का साफ स्क्रीनशॉट लें।\n"
            f"{custom_emoji('6201923889136672650','3️⃣')} स्क्रीनशॉट इसी बॉट में अपलोड करें।\n\n"
            f"{custom_emoji('6181503089170719301','🛡️')} Admin will verify your payment and approve your wallet credit.\n\n"
            f"{custom_emoji('6181503089170719301','🛡️')} एडमिन पेमेंट चेक करके आपका वॉलेट बैलेंस क्रेडिट करेगा।\n\n"
            f"{custom_emoji('5985346521103604145','⚠️')} <b>Do not upload edited or reused screenshots.</b>"
        )
        try:
            await context.bot.send_photo(user_id, photo=qr_id, caption=caption, parse_mode='HTML')
            context.user_data['state'] = 'WAIT_MANUAL_DEPOSIT_SCREENSHOT'
            await context.bot.send_message(user_id,
                UPLOAD_SCREENSHOT_TEXT(amount), parse_mode='HTML',
                reply_markup=InlineKeyboardMarkup([[button("❌ Cancel", "main_menu", style="danger")]]))
        except Exception:
            logging.exception("Manual QR send failed")
            await context.bot.send_message(user_id, "❌ Could not display the manual QR. Please contact admin.")

    elif data == "deposit_custom":
        await query.answer()
        context.user_data['state'] = 'WAIT_DEPOSIT_AMT'
        context.user_data['deposit_prompt_message_id'] = query.message.message_id
        await edit_user_screen(query,
            f"{custom_emoji('6183574246954901047','🇮🇳')} <b>CUSTOM DEPOSIT AMOUNT</b>\n\n"
            "Enter the amount in INR (minimum ₹1). Example: 10, 50, 100.",
            InlineKeyboardMarkup([[button(back_btn_txt, 'user_add_balance', style='danger')]]), parse_mode='HTML')

    elif data == "deposit_binance":
        context.user_data['state'] = None
        if is_payment_maintenance():
            await query.answer("Payments are under maintenance. Please try again later.", show_alert=True)
            return
        if not binance_available():
            await query.answer("Binance payment is not available right now. Please contact admin.", show_alert=True)
            return
        await query.answer()
        b_text, b_markup = build_binance_amount_menu()
        await edit_user_screen(query, b_text, b_markup, parse_mode='HTML')

    elif data.startswith("binamt_"):
        raw_amt = data.split("binamt_", 1)[1]
        if is_payment_maintenance() or not binance_available():
            await query.answer("Binance payment is not available right now. Please contact admin.", show_alert=True)
            return
        await query.answer()
        if raw_amt == "custom":
            context.user_data['state'] = 'WAIT_BINANCE_AMOUNT'
            await edit_user_screen(
                query,
                f"{custom_emoji(BINANCE_EMOJI_ID, '🟡')} <b>CUSTOM AMOUNT (USDT)</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n\n"
                f"{custom_emoji('5987583383021034169', '💵')} Enter the amount in USDT (minimum 1).\n"
                "Example: 5 or 12.5",
                InlineKeyboardMarkup([[button("Back", "deposit_binance", style="danger")]]), parse_mode='HTML')
            return
        try:
            pick = float(raw_amt)
            if not (1 <= pick <= 100000):
                raise ValueError
        except ValueError:
            await query.answer("Invalid amount.", show_alert=True)
            return
        b_text, b_markup = build_binance_payment_screen(context, pick, 'Wallet deposit')
        await edit_user_screen(query, b_text, b_markup, parse_mode='HTML')

    elif data.startswith("order_pay_binance_"):
        plan_id = data.split("order_pay_binance_", 1)[1]
        if is_payment_maintenance() or not binance_available():
            await query.answer("Binance payment is not available right now. Please contact admin.", show_alert=True)
            return
        b_plan = get_db_conn().execute(
            "SELECT product_pid, duration, price, reseller_price FROM plans WHERE id = ?", (plan_id,)).fetchone()
        if not b_plan:
            await query.answer("Plan not found.", show_alert=True)
            return
        await query.answer()
        b_prow = get_db_conn().execute("SELECT name FROM products WHERE pid = ?", (b_plan[0],)).fetchone()
        b_prod = b_prow[0] if b_prow else "Product"
        b_reseller = bool(get_user(user_id)[4])
        b_coupon = refresh_order_coupon(context, user_id)
        b_disc = float(b_coupon['discount']) if b_coupon else 0.0
        b_unit = get_effective_price(user_id, plan_id, b_plan[2], b_plan[3], b_reseller, b_plan[0])
        b_qty = max(1, min(20, int(context.user_data.get('order_quantity', 1))))
        b_total = round(round(b_unit * (1 - b_disc / 100), 2) * b_qty, 2)
        b_wallet = wallet_inr(user_id)
        b_due = round(b_total - b_wallet, 2) if b_wallet + 0.005 < b_total else b_total
        b_usdt = binance_usdt_for_inr(b_due)
        b_text, b_markup = build_binance_payment_screen(
            context, b_usdt, f"{b_prod} — {b_plan[1]} × {b_qty}", due_inr=b_due)
        await edit_user_screen(query, b_text, b_markup, parse_mode='HTML')

    elif data == "user_how_to_use":
        # Always acknowledge the callback, even if the guide is not configured.
        await query.answer()
        raw_guide = str(get_setting('how_to_use_video', '') or '').strip()
        guide = raw_guide.split()[0] if raw_guide else ''
        guide_text = (
            '<tg-emoji emoji-id="5807488863064559221">📖</tg-emoji> <b>HOW TO USE — VIDEO GUIDE</b>\n'
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            "Follow the video guide to learn how to purchase and use products."
        )
        guide_buttons = []
        if guide.startswith(('https://', 'http://')):
            guide_buttons.append([InlineKeyboardButton(text='Watch Video Guide', url=guide, api_kwargs={**({'style': 'primary'} if button_colors_enabled() else {}), 'icon_custom_emoji_id': '5118744200921219799'})])
        elif guide:
            guide_text += "\n\n⚠️ The saved video link is invalid. Please contact support."
        else:
            guide_text += "\n\n⏳ Video guide is not configured yet."
        guide_buttons.append([back_button('main_menu')])
        try:
            await edit_user_screen(query, guide_text, InlineKeyboardMarkup(guide_buttons), parse_mode='HTML')
        except Exception:
            logging.exception('How To Use navigation failed for user %s', user_id)
            # Independent fallback: the user must always receive a working screen.
            fallback = InlineKeyboardMarkup([[back_button('main_menu')]])
            await context.bot.send_message(chat_id=user_id,
                text='📖 HOW TO BUY\n\nThe guide could not be opened. Please try again.',
                reply_markup=fallback)

    elif data == "user_refer_earn":
        await query.answer()
        bot_username = context.bot.username
        ref_link = f"https://t.me/{bot_username}?start=ref_{user_id}"

        conn = get_db_conn()
        cursor = conn.cursor()
        cursor.execute("SELECT COUNT(*) FROM users WHERE referred_by = ?", (user_id,))
        total_refs = cursor.fetchone()[0]
        cursor.execute("SELECT COALESCE(SUM(paid_usdt),0) FROM history WHERE user_id IN (SELECT user_id FROM users WHERE referred_by=?)", (user_id,))
        purchase_total = float(cursor.fetchone()[0] or 0)
        # Show estimated 1% commission; do not invent an earned-wallet balance.
        earned = purchase_total * 0.01
        text = (
            f"{custom_emoji('6030822047150512346','🎁')} <b>REFERRAL PROGRAM</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            f"{custom_emoji('5987583383021034169','💰')} Earn 1% commission on every purchase made by your referrals.\n\n"
            f"{custom_emoji('5956561916573782596','📊')} <b>Your Stats</b>\n"
            f"{custom_emoji('5920344347152224466','👥')} Referrals: {total_refs}\n"
            f"{custom_emoji('5987583383021034169','💵')} Estimated 1% of recorded USDT orders: ${earned:.2f} USD\n"
            f"{custom_emoji('5807461353799030682','💼')} Ref balance: Not separately tracked\n\n"
            f"{custom_emoji('6030822047150512346','🔗')} <b>Your link</b>\n"
            f"<code>{html.escape(ref_link)}</code> (tap to copy)\n\n"
            f"{custom_emoji('5116093437300442328','📤')} Share &amp; earn!"
        )
        share_msg = f"Join using my referral link: {ref_link}"
        share_url = f"https://t.me/share/url?url={requests.utils.quote(ref_link, safe='')}&text={requests.utils.quote(share_msg)}"
        keyboard = [
            [InlineKeyboardButton('Share Now', url=share_url, api_kwargs={**({'style':'success'} if button_colors_enabled() else {}), 'icon_custom_emoji_id':'5233326571099534068'})],
            [button(back_btn_txt, 'main_menu')]
        ]
        await query.edit_message_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "user_lucky_spin":
        await query.answer()
        current_time = int(time.time())
        last_spin = user[8] if len(user) > 8 and user[8] is not None else 0
        cooldown = 86400

        ce = custom_emoji
        intro_text = (
            f"{ce('5994352358853709217','🎰')} <b>LUCKY SPIN</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            f"{ce('5994352358853709217','🎡')} Spin the wheel for rewards!\n"
            f"{ce('6030822047150512346','🎁')} <b>Possible prizes:</b>\n"
            f"— {ce('5987583383021034169','💰')} Free balance\n"
            f"— {ce('5994352358853709217','🎟')} Discount coupon\n"
            "— 😅 Better luck tomorrow\n\n"
            f"— {ce('5985616167740379273','⏰')} 1 FREE spin per day\n"
            f"— {ce('5807461353799030682','💼')} Your balance: ${wallet_usdt(user_id):.2f}\n\n"
            f"{ce('5874960879434338403','🍀')} Try your luck — it's free!"
        )

        if current_time - last_spin < cooldown:
            remaining = cooldown - (current_time - last_spin)
            hours, minutes, seconds = remaining // 3600, (remaining % 3600) // 60, remaining % 60
            result_row = get_db_conn().execute("SELECT result_text FROM spin_daily_results WHERE user_id=? AND spin_time=?", (user_id, int(last_spin))).fetchone()
            today_result = result_row[0] if result_row else "😢 No win this time"
            intro_text = (
                f"{ce('5994352358853709217','🎰')} <b>LUCKY SPIN</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n"
                f"{ce('5985616167740379273','⏰')} You already spun today!\n\n"
                f"— {ce('6030822047150512346','🎁')} Today's result:\n"
                f"{ce('5985346521103604145','😢')} {html.escape(today_result)}\n"
                f"— {ce('5807461353799030682','💼')} Your balance: ${wallet_usdt(user_id):.2f} USD\n\n"
                f"{ce('5985616167740379273','🌅')} Come back tomorrow for another free spin!"
            )
            keyboard = [[button(back_btn_txt, "main_menu")]]
        else:
            intro_text += (
                ""
            )
            keyboard = [
                [button("🎰 Spin Now", "user_spin_now")],
                [button(back_btn_txt, "main_menu")]
            ]

        await edit_user_screen(query, intro_text, InlineKeyboardMarkup(keyboard), parse_mode="HTML")

    elif data == "user_spin_now":
        current_time = int(time.time())
        last_spin = user[8] if len(user) > 8 and user[8] is not None else 0
        cooldown = 86400

        if current_time - last_spin < cooldown:
            remaining = cooldown - (current_time - last_spin)
            hours, minutes, seconds = remaining // 3600, (remaining % 3600) // 60, remaining % 60
            await query.answer(f"⏳ Next spin in {hours:02d}h {minutes:02d}m {seconds:02d}s...", show_alert=True)
            return

        if user_id in SPIN_IN_PROGRESS:
            await query.answer("⏳ Dice is rolling...")
            return
        SPIN_IN_PROGRESS.add(user_id)

        try:
            await query.answer()

            # lock today's spin immediately (no double spins)
            conn = get_db_conn()
            cursor = conn.cursor()
            cursor.execute("UPDATE users SET last_spin_time = ? WHERE user_id = ?", (current_time, user_id))
            conn.commit()

            try:
                await query.edit_message_text(
                    f"{custom_emoji('5436223446092634865', '🎰')} <b>Spinning....</b>",
                    parse_mode="HTML"
                )
            except Exception:
                logging.exception("Unable to show spinning screen")
            dice_value = random.randint(1, 7)
            await asyncio.sleep(1)

            s = get_spin_settings()
            keyboard = [[button(back_btn_txt, "main_menu")]]

            if dice_value in SPIN_LOSS_FACES:
                spin_result = (
                    f"{custom_emoji('5994352358853709217','🎰')} <b>LUCKY SPIN</b>\n"
                    "━━━━━━━━━━━━━━━━━━━━\n"
                    f"{custom_emoji('5985346521103604145','😢')} <b>Better luck tomorrow!</b>\n\n"
                    f"{custom_emoji('5985616167740379273','🌅')} Come back tomorrow for another free spin!"
                )
            elif dice_value == SPIN_COUPON_FACE:
                discount = round(random.uniform(s['coup_min'], s['coup_max']), 2)
                code, expires_at = create_coupon(
                    discount_percent=discount, max_users=1, valid_hours=s['coupon_validity_hours'],
                    source='spin', owner_user_id=user_id, prefix="SPIN"
                )
                spin_result = (
                    f"{SPIN_TITLE}\n\n"
                    
                    f"{custom_emoji('5994502837327892086','🎉')} <b>JACKPOT! Coupon Win</b> {custom_emoji('5994502837327892086','🎉')}\n\n"
                    f"{custom_emoji('5987802868734760945','🎟️')} Your Coupon: <code>{html.escape(code)}</code> ({discount:.2f}% OFF)\n"
                    f"{custom_emoji('6008104758236156926','💸')} Use it on the order screen to get a discount"
                )
            else:
                reward = s['bal_min'] if dice_value == SPIN_MIN_FACE else s['bal_max']
                reward = round(float(reward), 2)
                cursor.execute("UPDATE users SET balance = balance + ? WHERE user_id = ?", (reward, user_id))
                conn.commit()
                spin_result = (
                    f"{SPIN_TITLE}\n\n"
                    
                    f"🎉 <b>Congratulations!</b>\n\n"
                    f"💰 You won <b>₹{fmt_amount(reward)}</b> balance\n"
                    f"✅ Added to your wallet"
                )

            if dice_value in SPIN_LOSS_FACES:
                stored_result = "😢 No win this time"
            elif dice_value == SPIN_COUPON_FACE:
                stored_result = f"🎟️ Coupon: {code} ({discount:.2f}% OFF)"
            else:
                stored_result = f"🎉 Won ₹{reward:.2f} balance"
            conn.execute("INSERT OR REPLACE INTO spin_daily_results(user_id,spin_time,result_text) VALUES(?,?,?)", (user_id,current_time,stored_result))
            conn.commit()
            await query.edit_message_text(spin_result, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(keyboard))
        finally:
            SPIN_IN_PROGRESS.discard(user_id)

    elif data == "user_support":
        await query.answer()
        context.user_data['state'] = None
        s_uname = get_support_username().replace("@", "")
        keyboard = [
            [url_button("Chat With Admin", f"https://t.me/{s_uname}" if s_uname else f"tg://user?id={ADMIN_ID}")],
            [button("Open Ticket", "user_open_ticket")],
            [button(back_btn_txt, "main_menu")]
        ]
        await query.edit_message_text(build_support_text(), parse_mode="HTML", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "user_open_ticket":
        await query.answer()
        ticket_id = generate_ticket_id()
        conn = get_db_conn()
        conn.execute("INSERT INTO tickets (ticket_id, user_id, status) VALUES (?, ?, 'open')", (ticket_id, user_id))
        conn.commit()
        context.user_data['state'] = 'WAIT_TICKET_MSG'
        context.user_data['open_ticket_id'] = ticket_id
        e = custom_emoji
        text = (f"{e('5904258298764334001','🎫')} <b>TICKET CREATED</b> {e('5904258298764334001','🎫')}\n"
                "━━━━━━━━━━━━━━━━━━━━\n\n"
                f"{e('6247031650018927149','🆔')} Ticket ID: <code>{ticket_id}</code>\n\n"
                f"{e('5879841310902324730','✍️')} Type your message or problem now.\n\n"
                "Our admin will receive it instantly and reply to you right here.")
        await query.edit_message_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup([[button(back_btn_txt, "user_support")]]))

    elif data == "user_upgrade_reseller":
        if not is_reseller_enabled():
            await query.answer("Reseller unlock is currently disabled.", show_alert=True)
            return
        try:
            await query.answer()
        except Exception:
            pass
        deposited, required, upgraded = reseller_progress(user_id)
        rate = usdt_rate()
        if is_free_reseller():
            required = 0.0
        remaining = max(0.0, required - deposited)
        percent = 100 if is_free_reseller() else min(100, max(0, round(100 * deposited / max(required, 0.01))))
        filled = 10 if is_free_reseller() else min(10, max(0, int(10 * min(deposited / max(required, 0.01), 1))))
        bar = "█" * filled + "░" * (10 - filled)
        ce = custom_emoji
        money = lambda: ce('5987583383021034169', '💰')
        rocket = lambda: ce('6008104758236156926', '🚀')
        bot_username = '@' + (context.bot.username or 'AllStoreShopBot')
        text = (
            f"{money()} <b>BECOME A RESELLER TODAY!</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{money()} <b>Minimum Deposit: ₹{required:.2f}</b>\n\n"
            f"{rocket()} <b>Automatic Reseller Upgrade!</b>\n"
            f"├ {money()} Deposit just ₹{required:.2f}\n"
            f"├ {ce('5879501875341955281','⚡')} Automatic reseller activation\n"
            f"├ {ce('6005570495603282482','💎')} Unlock exclusive seller pricing\n"
            f"├ {ce('5985596818912712352','🌐')} Best For Your Website And Bots\n"
            f"├ {ce('6030822047150512346','📦')} Bulk Keys Available\n"
            f"├ {ce('6181528992118481286','🤖')} Create Your Own Store Bot\n"
            f"├ {ce('5988023995125993550','⚙️')} Manage Products, Prices & Keys\n"
            f"├ {ce('5987583383021034169','👛')} Wallet-Based Bot Purchases\n"
            f"└ {rocket()} Low Prices All\n\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            f"{rocket()} <b>No Manual Approval Required!</b>\n"
            f"{money()} Deposit → {ce('5879501875341955281','⚡')} Auto Upgrade → {rocket()} Start Selling\n\n"
            f"{ce('5956561916573782596','🚀')} <b>Bot username:</b> {bot_username}\n\n"
            f"{ce('5956561916573782596','📊')} <b>Your progress</b>\n"
            f"— {bar}  {percent}%\n"
            f"— {money()} Deposited so far: ₹{deposited:.2f}\n"
            f"— {ce('5983399041197675256','🎯')} Remaining to qualify: ₹{remaining:.2f}\n\n"
            "Deposits stay in your wallet; no upgrade charge."
        )
        if upgraded:
            rows = [[button("Reseller Dashboard", "user_reseller_dashboard", style="success")],
                    [button("Back", "main_menu", style="danger")]]
        elif is_free_reseller():
            rows = [[button("Activate Free Reseller", "user_reseller_upgrade_now", style="success")],
                    [button("Back", "main_menu", style="danger")]]
        elif deposited + 0.000001 >= required:
            rows = [[button("Activate Reseller", "user_reseller_upgrade_now", style="success")],
                    [button("Back", "main_menu", style="danger")]]
        else:
            rows = [[button("Add Balance", "user_add_balance", style="success")],
                    [button("Back", "main_menu", style="danger")]]
        # Strip custom emoji markup for a universally valid HTML fallback.
        # Telegram rejects some custom emoji entities in edited messages.
        try:
            await edit_user_screen(query, text, InlineKeyboardMarkup(rows), parse_mode="HTML")
        except Exception:
            logging.exception("Reseller screen render failed")
            fallback = re.sub(r'<tg-emoji[^>]*>(.*?)</tg-emoji>', r'\1', text)
            fallback = re.sub(r'<[^>]+>', '', fallback)
            await edit_user_screen(query, fallback, InlineKeyboardMarkup(rows))

    elif data == "user_reseller_dashboard":
        await query.answer()
        if not reseller_progress(user_id)[2]:
            await edit_user_screen(query, "Activate Reseller first to access the dashboard.", InlineKeyboardMarkup([[button("Reseller", "user_upgrade_reseller")]]))
            return
        conn = get_db_conn()
        cursor = conn.cursor()
        cursor.execute("SELECT COUNT(*), COALESCE(SUM(price), 0) FROM history WHERE user_id = ?", (user_id,))
        row = cursor.fetchone()
        orders = row[0] if row and row[0] is not None else 0
        spend = row[1] if row and row[1] is not None else 0.0
        bal = wallet_usdt(user_id)
        rate = usdt_rate()
        e = custom_emoji
        text = (
            f"{e('5805553606635559688','🌟')} <b>RESELLER DASHBOARD</b> {e('5805553606635559688','🌟')}\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{e('5890925363067886150','💎')} <b>Your Benefits:</b>\n\n"
            "• Special reseller prices on ALL products\n"
            "• Priority support — jump the queue\n"
            "• Balance tracking dashboard\n"
            "• Unlock bulk buying for your own customers\n"
            "• Create your own Telegram store bot (hosted for you)\n"
            "• Lifetime reseller access\n\n"
            f"{e('5233326571099534068','💰')} Wallet Balance: ₹{bal*rate:.2f}\n"
            f"{e('6030822047150512346','🛍')} Total Orders: {orders}\n"
            f"{e('5987583383021034169','💸')} Total Spend: ₹{spend:.2f}\n\n"
            f"{e('5956561916573782596','🚀')} Keep enjoying your reseller perks!"
        )
        keyboard = [
            [button(BTN_TEXT["btn_add_bal"], "user_add_balance"), button("My Keys", "user_history")],
            *([[*([_pbtn("Create My Shop Bot", "rb_new", "create_bot_menu", "primary")] if can_see_create_bot(True) else []), _pbtn("📂 My Bots", "rb_home", "box", "success")]] if not IS_CHILD_BOT else []),
            [button(back_btn_txt, "main_menu")]
        ]
        await query.edit_message_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "user_reseller_upgrade_now":
        await query.answer()
        success, text = await finalize_reseller_upgrade(context, user_id)
        if success:
            await notify_reseller_admin(context, user_id)
        deposited, required, upgraded = reseller_progress(user_id)
        if upgraded:
            msg = (f"{custom_emoji('5994502837327892086','🎉')} <b>Upgrade Successful</b>\n"
               f"{custom_emoji('5776375003280838798','💎')} You Are Now A Reseller")
            await edit_user_screen(query, msg, InlineKeyboardMarkup([[button("Reseller Dashboard", "user_reseller_dashboard", style="success")], [button("Shop Now", "user_shop", style="primary")]]), parse_mode='HTML')
        else:
            await query.edit_message_text(text, reply_markup=InlineKeyboardMarkup([[button("💰 Add Balance", "user_add_balance", style="success")], [button("🔙 Back", "main_menu", style="danger")]]))

    elif data in ("user_history", "user_my_keys", "my_keys") or data.startswith("user_history_page_"):
        await query.answer()
        try:
            page = max(0, int(data.rsplit('_', 1)[1])) if data.startswith('user_history_page_') else 0
        except ValueError:
            page = 0
        conn = get_db_conn()
        esc = lambda v: html.escape(str(v if v is not None else ''))
        ce = custom_emoji
        em = lambda eid, icon: ce(eid, icon)
        orders = conn.execute('SELECT date,item_name,key_value,price,paid_usdt,order_id,purchase_method FROM history WHERE user_id=? ORDER BY date DESC', (user_id,)).fetchall()
        deposits = conn.execute("SELECT date,amount,provider,usdt_credit,order_id FROM payments WHERE user_id=? AND status='SUCCESS' AND (purpose='balance' OR purpose IS NULL) ORDER BY date DESC", (user_id,)).fetchall()
        spent = sum(float(r[4] or 0) or float(r[3] or 0)/usdt_rate() for r in orders)
        deposited = sum(float(r[3] or 0) or float(r[1] or 0)/usdt_rate() for r in deposits)
        entries = [('order', r) for r in orders] + [('deposit', r) for r in deposits]
        entries.sort(key=lambda r: str(r[1][0] or ''), reverse=True)
        page_size = 5
        pages = max(1, (len(entries)+page_size-1)//page_size)
        page = min(page, pages-1)
        header = (f"{em('5956561916573782596','📜')} <b>ALL HISTORY</b>\n━━━━━━━━━━━━━━━━━━━━\n\n"
                  f"— {em('5987583383021034169','💎')} Total spent: ${spent:.2f} USD ({len(orders)} orders)\n"
                  f"— {em('5877307202888273539','📥')} Total deposited: ₹{deposited*usdt_rate():.2f} ({len(deposits)} deposits)\n\n")
        body = ''
        deposit_header_shown = False
        for kind, row in entries[page*page_size:(page+1)*page_size]:
            date_str = to_ist_str(row[0]) if row[0] else 'N/A'
            try:
                dt = datetime.strptime(str(row[0])[:19], '%Y-%m-%d %H:%M:%S') + IST_OFFSET
                date_str = dt.strftime('%b %d · %H:%M IST')
            except (ValueError, TypeError): pass
            if kind == 'order':
                date_val,item,key,price,usd,order_id,method = row
                paid = float(usd or 0) or float(price or 0)/usdt_rate()
                payment_label = 'UPI' if 'upi' in str(method or '').lower() else 'Wallet'
                body += (f"{em('5778335621491723621','✅')} <b>{esc(order_id or 'ORDER')}</b>\n"
                         f"— {em('6005570495603282482','📦')} {esc(item)}\n"
                         f"— {em('5987583383021034169','💰')} ${paid:.2f} USD · {payment_label}\n"
                         f"— {em('5843799474362652262','🕒')} {esc(date_str)}\n"
                         f"— {em('6005570495603282482','🔑')} Key: <code>{esc(str(key or '')[:400])}</code>\n\n")
            else:
                if not deposit_header_shown:
                    body += f"{em('6030822047150512346','📥')} <b>Recent Deposits</b>\n\n"
                    deposit_header_shown = True
                date_val,inr,provider,usd,order_id = row
                credit = float(usd or 0) or float(inr or 0)/usdt_rate()
                body += (f"{em('5985596818912712352','✅')} <b>{esc(order_id or 'DEPOSIT')}</b>\n"
                         f"— {em('5987583383021034169','💰')} ₹{float(inr or 0):.2f} INR (≈ ${credit:.2f} USD) · {em('6183574246954901047','🇮🇳')} {esc(str(provider or 'UPI').upper())}\n"
                         f"— {em('5843799474362652262','🕒')} {esc(date_str)}\n\n")
        if not entries: body = 'No orders or deposits yet.'
        text = header + body
        if len(text) > 3900:
            text = header + 'This page has long keys. Use Export All Orders to see full details.'
        nav = []
        if page: nav.append(button('Previous', f'user_history_page_{page-1}'))
        if page < pages-1: nav.append(button('Next', f'user_history_page_{page+1}'))
        keyboard = ([nav] if nav else []) + ([[button('Export All Orders', 'user_export_orders')]] if orders else []) + [[button(back_btn_txt, 'main_menu')]]
        await edit_user_screen(query, text, InlineKeyboardMarkup(keyboard), parse_mode='HTML')

    elif data == "user_export_orders":
        cursor = get_db_conn().cursor()
        cursor.execute("SELECT COUNT(*) FROM history WHERE user_id = ?", (user_id,))
        cnt = (cursor.fetchone() or [0])[0] or 0
        if cnt == 0:
            await query.answer("📭 No orders found to export.", show_alert=True)
            return
        await query.answer("⏳ Preparing your file...")
        try:
            txt = build_user_orders_txt(user_id)
            await send_txt_file(
                context.bot, user_id, txt, f"orders_{user_id}.txt",
                caption=f"{custom_emoji('5875206779196935950', '📄')} All your orders ({cnt})",
                parse_mode='HTML',
            )
        except Exception as e:
            logging.error(f"Failed to export orders for {user_id}: {e}")
            try:
                await context.bot.send_message(chat_id=user_id, text="❌ Failed to create the file. Please try again.")
            except Exception:
                pass

    elif data == "user_shop":
        await query.answer()
        conn = get_db_conn()
        cursor = conn.cursor()
        cursor.execute("SELECT pid, name, is_maintenance, emoji_id FROM products ORDER BY sort_order, name")
        products = cursor.fetchall()

        keyboard = []
        offer_pct = get_global_offer_percent()
        if not products:
            text = (
                SHOP_HEADER_TEXT + "\n\nNo products available yet. Please check back later."
            )
        else:
            text = SHOP_HEADER_TEXT
            if offer_pct > 0:
                text += f"\n\n{custom_emoji('5875180111744995604', '🎁')} SPECIAL OFFER: {offer_pct}% OFF on everything! {custom_emoji('5875180111744995604', '🎁')}"
            product_buttons = []
            for p in products:
                pid, pname = p[0], p[1]
                in_maint = len(p) > 2 and p[2]
                product_buttons.append(product_emoji_button(
                    pname, f"shop_prod_{pid}", p[3] or "",
                    style=("danger" if in_maint else "success"),
                    maintenance=bool(in_maint)
                ))
            # Two products side by side; final odd product occupies its own row.
            width = 1 if get_setting("shop_product_layout", "zigzag") == "line" else 2
            for i in range(0, len(product_buttons), width):
                keyboard.append(product_buttons[i:i + width])

        keyboard.append([button(back_btn_txt, "main_menu")])
        await query.edit_message_text(text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("shop_prod_"):
        await query.answer()
        pid = data.split("_", 2)[2]
        await show_product_plans_menu(update, context, pid, user_id)

    elif data.startswith('usdt_buy_'):
        await query.answer()
        plan_id = data.rsplit('_',1)[1]
        check = get_db_conn().execute("SELECT product_pid,duration FROM plans WHERE id=?", (plan_id,)).fetchone()
        if not check or not plan_stock_available(check[0], check[1], plan_id):
            await query.answer("Out of stock", show_alert=True)
            return
        context.user_data['usdt_purchase_plan'] = str(plan_id)
        try:
            success, result, group_link, pid, prod_name = await finalize_purchase(context, user_id, plan_id, purchase_type='USDT Wallet')
        finally:
            context.user_data.pop('usdt_purchase_plan', None)
        await deliver_purchase_result(context, user_id, result, BTN_TEXT['btn_back'], group_link)
        if success and pid:
            await deliver_product_apks(context, user_id, pid, prod_name)

    elif data.startswith('qty_back_'):
        await query.answer()
        await show_quantity_selector(query, context, data.rsplit('_', 1)[-1])

    elif data.startswith('qty_noop_'):
        await query.answer()

    elif data.startswith(('qty_plus_', 'qty_minus_')):
        plan_id = data.rsplit('_', 1)[-1]
        old = int(context.user_data.get('order_quantity', 1))
        context.user_data['order_quantity'] = max(1, min(20, old + (1 if data.startswith('qty_plus_') else -1)))
        await query.answer()
        await show_quantity_selector(query, context, plan_id)

    elif data.startswith('qty_continue_'):
        plan_id = data.rsplit('_', 1)[-1]
        row = get_db_conn().execute('SELECT product_pid,duration,price,reseller_price FROM plans WHERE id=?', (plan_id,)).fetchone()
        if not row:
            await query.answer('Plan not found', show_alert=True)
            return
        prod = get_db_conn().execute('SELECT name FROM products WHERE pid=?', (row[0],)).fetchone()
        reseller = bool(get_user(user_id)[4])
        cost = get_effective_price(user_id, plan_id, row[2], row[3], reseller, row[0])
        await query.answer()
        await show_order_summary(query, context, plan_id, prod[0] if prod else 'Product', row[1], cost)

    elif data.startswith("buy_final_"):
        plan_id = data.split("_", 2)[2]
        try:
            conn = get_db_conn()
            cursor = conn.cursor()
            cursor.execute("SELECT product_pid, duration, price, reseller_price FROM plans WHERE id = ?", (plan_id,))
            plan = cursor.fetchone()

            if not plan:
                await query.answer("❌ Plan not found!", show_alert=True)
                return

            cursor.execute("SELECT name, is_maintenance FROM products WHERE pid = ?", (plan[0],))
            prod_row = cursor.fetchone()
            prod_name = prod_row[0] if prod_row else "Unknown Product"
            in_maint = prod_row and len(prod_row) > 1 and prod_row[1]

            if in_maint:
                await query.answer()
                text = f"🛠 *{md_escape(prod_name)}*\n\nThis product is in maintenance now\\. Please check back later\\."
                await query.edit_message_text(text, parse_mode="MarkdownV2", reply_markup=InlineKeyboardMarkup([[button(back_btn_txt, "main_menu")]]))
                return

            stock_flag = conn.execute("SELECT COALESCE(is_stock_out,0) FROM products WHERE pid=?", (plan[0],)).fetchone()
            if (stock_flag and stock_flag[0]) or not plan_stock_available(plan[0], plan[1], plan_id):
                await query.answer("❌ OUT OF STOCK", show_alert=True)
                return

            cursor.execute("SELECT balance, is_reseller FROM users WHERE user_id = ?", (user_id,))
            b_row = cursor.fetchone()
            balance = b_row[0] if b_row and b_row[0] is not None else 0.0
            is_reseller = b_row[1] if b_row and b_row[1] is not None else 0

            cost = get_effective_price(user_id, plan_id, plan[2], plan[3], is_reseller, plan[0])
            await query.answer()

            context.user_data['order_pid'] = plan[0]
            context.user_data['order_plan_id'] = plan_id
            refresh_order_coupon(context, user_id)

            context.user_data['order_flow'] = 'quantity'
            context.user_data['order_quantity'] = 1
            await show_quantity_selector(query, context, plan_id)
        except Exception as e:
            logging.error(f"buy_final_ failed for user {user_id}, plan {plan_id}: {e}")
            try:
                await query.answer("Unable to open this plan. Please try again.", show_alert=True)
            except Exception:
                pass

    elif data == "profile_redeem_coupon":
        await query.answer()
        context.user_data['state'] = 'WAIT_PROFILE_COUPON_CODE'
        await edit_user_screen(query,
            f"{custom_emoji('5987802868734760945','🎟️')} <b>REDEEM COUPON</b>\n\nEnter your coupon code. Discount applies only when you buy a product.",
            InlineKeyboardMarkup([[back_button('user_profile')]]), parse_mode="HTML"
        )

    elif data == "order_redeem_coupon":
        await query.answer()
        context.user_data['state'] = 'WAIT_ORDER_COUPON_CODE'
        flow = context.user_data.get('order_flow', 'summary')
        back_cb = "confirm_back_purchase" if flow == 'confirm' else (f"qty_back_{context.user_data.get('order_plan_id')}" if flow == 'quantity' else "order_back_summary")
        await query.edit_message_text(
            f"{custom_emoji('5987802868734760945','🎟️')} <b>Enter your coupon code:</b>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[button(back_btn_txt, back_cb)]])
        )

    elif data == "order_back_summary":
        await query.answer()
        context.user_data['state'] = None
        plan_id = context.user_data.get('order_plan_id')
        if not plan_id:
            await start(update, context)
            return
        conn = get_db_conn()
        cursor = conn.cursor()
        cursor.execute("SELECT product_pid, duration, price, reseller_price FROM plans WHERE id = ?", (plan_id,))
        plan = cursor.fetchone()
        if not plan:
            await start(update, context)
            return
        cursor.execute("SELECT name FROM products WHERE pid = ?", (plan[0],))
        prow = cursor.fetchone()
        cursor.execute("SELECT is_reseller FROM users WHERE user_id = ?", (user_id,))
        r = cursor.fetchone()
        is_reseller = r[0] if r else 0
        cost = get_effective_price(user_id, plan_id, plan[2], plan[3], is_reseller, plan[0])
        await show_order_summary(query, context, plan_id, prow[0] if prow else "Product", plan[1], cost)

    elif data == "confirm_back_purchase":
        await query.answer()
        context.user_data['state'] = None
        plan_id = context.user_data.get('order_plan_id')
        if not plan_id:
            await start(update, context)
            return
        conn = get_db_conn()
        cursor = conn.cursor()
        cursor.execute("SELECT product_pid, duration, price, reseller_price FROM plans WHERE id = ?", (plan_id,))
        plan = cursor.fetchone()
        if not plan:
            await start(update, context)
            return
        cursor.execute("SELECT name FROM products WHERE pid = ?", (plan[0],))
        prow = cursor.fetchone()
        cursor.execute("SELECT balance, is_reseller FROM users WHERE user_id = ?", (user_id,))
        r = cursor.fetchone()
        balance = r[0] if r and r[0] is not None else 0.0
        is_reseller = r[1] if r else 0
        cost = get_effective_price(user_id, plan_id, plan[2], plan[3], is_reseller, plan[0])
        await show_confirm_purchase(query, context, plan_id, prow[0] if prow else "Product", plan[1], cost, balance)

    elif data.startswith("main_checkout_") and not IS_CHILD_BOT:
        plan_id = data.rsplit("_", 1)[-1]
        row = get_db_conn().execute(
            "SELECT pl.product_pid,pl.duration,pl.price,pl.reseller_price,p.name "
            "FROM plans pl JOIN products p ON p.pid=pl.product_pid WHERE pl.id=?", (plan_id,)
        ).fetchone()
        if not row:
            await query.answer("Plan no longer available", show_alert=True)
            return
        context.user_data['order_plan_id'] = plan_id
        qty = max(1, min(20, int(context.user_data.get('order_quantity', 1))))
        coupon = refresh_order_coupon(context, user_id)
        discount = float(coupon['discount']) if coupon else 0.0
        reseller = bool(get_user(user_id)[4])
        unit = get_effective_price(user_id, plan_id, row[2], row[3], reseller, row[0])
        total = round(round(unit * (1 - discount / 100), 2) * qty, 2)
        e = custom_emoji
        msg = (f"{e('6181528992118481286','🛍️')} <b>CONFIRM YOUR ORDER</b>\n"
               "━━━━━━━━━━━━━━━━━━━━\n\n"
               f"{e('6037249452824072506','📦')} <b>Product:</b> {html.escape(str(row[4]))}\n"
               f"{e('5843799474362652262','⏱️')} <b>Plan:</b> {html.escape(str(row[1]))}\n"
               f"{e('5956561916573782596','🔢')} <b>Quantity:</b> {qty}\n"
               f"{e('5987583383021034169','💰')} <b>Total:</b> ₹{total:.2f}\n"
               f"{e('6008104758236156926','👛')} <b>Wallet:</b> ₹{wallet_usdt(user_id)*usdt_rate():.2f}\n\n"
               f"{e('5776375003280838798','✅')} <b>Payment Protection:</b> Wallet charged only for delivered keys.\n"
               "━━━━━━━━━━━━━━━━━━━━")
        await query.answer()
        await query.edit_message_text(msg, parse_mode='HTML', reply_markup=InlineKeyboardMarkup([
            [button('Confirm Purchase', f'main_confirm_{plan_id}', style='success')],
            [back_button(f'qty_back_{plan_id}')]
        ]))

    elif data.startswith("child_checkout_") and IS_CHILD_BOT:
        plan_id = data.rsplit("_", 1)[-1]
        row = get_db_conn().execute(
            "SELECT pl.product_pid,pl.duration,pl.price,pl.reseller_price,p.name "
            "FROM plans pl JOIN products p ON p.pid=pl.product_pid WHERE pl.id=?", (plan_id,)
        ).fetchone()
        if not row:
            await query.answer("Plan no longer available", show_alert=True)
            return
        context.user_data['order_plan_id'] = plan_id
        qty = max(1, min(20, int(context.user_data.get('order_quantity', 1))))
        coupon = refresh_order_coupon(context, user_id)
        discount = float(coupon['discount']) if coupon else 0.0
        reseller = bool(get_user(user_id)[4])
        unit = get_effective_price(user_id, plan_id, row[2], row[3], reseller, row[0])
        total = round(round(unit * (1 - discount / 100), 2) * qty, 2)
        e = custom_emoji
        msg = (f"{e('6181528992118481286','🛍️')} <b>CONFIRM YOUR ORDER</b>\n"
               "━━━━━━━━━━━━━━━━━━━━\n\n"
               f"{e('6037249452824072506','📦')} <b>Product:</b> {html.escape(row[4])}\n"
               f"{e('5843799474362652262','⏱️')} <b>Plan:</b> {html.escape(row[1])}\n"
               f"{e('5956561916573782596','🔢')} <b>Quantity:</b> {qty}\n"
               f"{e('5987583383021034169','💰')} <b>Total:</b> ₹{total:.2f}\n"
               f"{e('6008104758236156926','👛')} <b>Wallet:</b> ₹{wallet_inr(user_id):.2f}\n\n"
               f"{e('5776375003280838798','✅')} <b>Payment Protection:</b> Wallet charged only for delivered keys.\n"
               "━━━━━━━━━━━━━━━━━━━━")
        await query.answer()
        await query.edit_message_text(msg, parse_mode='HTML', reply_markup=InlineKeyboardMarkup([
            [button('Confirm Purchase', f'child_confirm_{plan_id}', style='success')],
            [back_button(f'qty_back_{plan_id}')]
        ]))

    elif data.startswith(("wallet_pay_", "child_confirm_", "main_confirm_")):
        plan_id = data.rsplit("_", 1)[-1]
        if data.startswith('child_confirm_') and not IS_CHILD_BOT:
            await query.answer('Unavailable', show_alert=True)
            return
        if user_id in PROCESSING_PURCHASES:
            await query.answer("⏳ Purchase already processing", show_alert=True)
            return
        PROCESSING_PURCHASES.add(user_id)
        try:
            await query.answer()
            row = get_db_conn().execute("SELECT is_reseller FROM users WHERE user_id=?", (user_id,)).fetchone()
            is_reseller = bool(row and row[0])
            plan_row = get_db_conn().execute("SELECT product_pid,price,reseller_price,duration FROM plans WHERE id=?", (plan_id,)).fetchone()
            if not plan_row:
                await query.answer('Plan not found', show_alert=True)
                return
            coupon = refresh_order_coupon(context, user_id)
            discount = float(coupon['discount']) if coupon else 0
            unit_price = get_effective_price(user_id, plan_id, plan_row[1], plan_row[2], is_reseller, plan_row[0])
            qty = max(1, min(20, int(context.user_data.get('order_quantity', 1))))
            total_inr = round(round(unit_price * (1 - discount / 100), 2) * qty, 2)
            usdt_cost = round(total_inr / usdt_rate(), 8)
            use_usdt = wallet_usdt(user_id) * usdt_rate() + 0.005 >= total_inr
            if not use_usdt:
                available_inr = wallet_inr(user_id)
                if get_setting('deposit_mode', 'auto').lower() == 'manual':
                    manual_due = round(max(0.0, total_inr - available_inr), 2)
                    product_row = get_db_conn().execute("SELECT name FROM products WHERE pid=?", (plan_row[0],)).fetchone()
                    product_name = product_row[0] if product_row else "Product"
                    purpose = f"{product_name} — {plan_row[3]} × {qty}"
                    await send_manual_checkout_qr(
                        context, user_id, manual_due, purpose, plan_id=plan_id,
                        quantity=qty, discount=discount,
                        coupon_code=(coupon.get('code', '') if coupon else ''))
                    return
                # AUTO mode: skip the insufficient-balance message and open a gateway QR.
                wallet_used_inr = max(0.0, min(available_inr, total_inr))
                upi_due_inr = round(total_inr - wallet_used_inr, 2)
                if upi_due_inr < 0.01:
                    await context.bot.send_message(user_id, "⚠️ Unable to calculate the remaining payment. Please try again.")
                    return
                context.user_data['pending_upi_wallet_used'] = wallet_used_inr
                context.user_data['pending_upi_quantity'] = qty
                context.user_data['pending_upi_discount'] = float(discount or 0)
                product_row = get_db_conn().execute("SELECT name FROM products WHERE pid=?", (plan_row[0],)).fetchone()
                product_name = product_row[0] if product_row else "Product"
                ok, info = await raise_payment_qr(
                    context, user_id, round(upi_due_inr / usdt_rate(), 8), 0,
                    purpose='plan', plan_id=plan_id, label=f"{product_name} ({plan_row[3]})",
                    item_name=product_name, plan_label=str(plan_row[3]), price=upi_due_inr,
                    wallet_used=wallet_used_inr, full_total=total_inr)
                if not ok:
                    await context.bot.send_message(
                        user_id,
                        f"{custom_emoji('5881702736843511327','⚠️')} <b>Auto UPI could not generate a QR.</b>\n"
                        "Please try Add Balance and select Manual Deposit, or contact support.",
                        parse_mode='HTML',
                        reply_markup=InlineKeyboardMarkup([[button("💰 Add Balance", "user_add_balance", style="primary")]]))
                return
            # Remove order summary only after wallet balance is confirmed.
            try:
                await query.message.delete()
            except Exception as exc:
                logging.warning('Could not delete wallet order summary: %s', exc)
            context.user_data['usdt_purchase_plan'] = str(plan_id)
            try:
                success, result, group_link, pid, prod_name = await finalize_bulk_purchase(
                    context, user_id, plan_id, context.user_data.get('order_quantity', 1),
                    purchase_type='USDT Wallet', discount=discount)
            finally:
                context.user_data.pop('usdt_purchase_plan', None)
            if success and coupon:
                redeem_coupon_for_user(coupon['code'], user_id)
                coupon_row = get_coupon(coupon['code'])
                if coupon_row:
                    await notify_admin_coupon_used(context, user_id, coupon_row)
                context.user_data.pop('order_coupon', None)
            if not success:
                # Keep the same plan and quantity for direct wallet retry.
                retry = InlineKeyboardMarkup([
                    [button('Retry', f'wallet_pay_{plan_id}', style='primary')],
                    [back_button('user_shop')]
                ])
                try:
                    failure_header = (f"{custom_emoji('5985346521103604145','❌')} <b>ORDER FAILED</b>\n"
                                      "━━━━━━━━━━━━━━━━━━━━\n\n")
                    await context.bot.send_message(user_id, failure_header + result, parse_mode='HTML', reply_markup=retry)
                except Exception:
                    plain = re.sub(r'<[^>]*>', '', re.sub(r'<tg-emoji[^>]*>(.*?)</tg-emoji>', r'\1', str(result)))
                    await context.bot.send_message(user_id, html.unescape(plain), reply_markup=retry)
            else:
                await deliver_purchase_result(context, user_id, result, group_link=group_link)
            if success and pid:
                await deliver_product_apks(context, user_id, pid, prod_name)
        except Exception:
            logging.exception("Wallet purchase failed")
            await context.bot.send_message(chat_id=user_id, text="⚠️ Purchase could not be completed. Please contact support if balance was deducted.")
        finally:
            PROCESSING_PURCHASES.discard(user_id)

    elif data.startswith("order_pay_upi_"):
        plan_id = data.split("order_pay_upi_", 1)[1]
        await query.answer()
        conn = get_db_conn()
        cursor = conn.cursor()
        cursor.execute("SELECT product_pid, duration, price, reseller_price FROM plans WHERE id = ?", (plan_id,))
        plan = cursor.fetchone()
        if not plan:
            await query.edit_message_text("❌ Plan not found.")
            return
        cursor.execute("SELECT name FROM products WHERE pid = ?", (plan[0],))
        prow = cursor.fetchone()
        prod_name = prow[0] if prow else "Product"
        cursor.execute("SELECT balance, is_reseller FROM users WHERE user_id = ?", (user_id,))
        b = cursor.fetchone()
        balance = b[0] if b and b[0] is not None else 0.0
        is_reseller = b[1] if b and b[1] is not None else 0
        base_cost = get_effective_price(user_id, plan_id, plan[2], plan[3], is_reseller, plan[0])

        coupon = refresh_order_coupon(context, user_id)
        final_cost = base_cost
        if coupon:
            final_cost = round(base_cost * (1 - coupon['discount'] / 100), 2)

        try:
            await query.message.delete()
        except Exception:
            pass

        loading_msg = await context.bot.send_message(
            chat_id=user_id,
            text="⏳ *Generating QR\\.\\.\\.*",
            parse_mode="MarkdownV2"
        )

        qty = max(1, min(20, int(context.user_data.get("order_quantity", 1))))
        full_price_inr = round(round(final_cost, 2) * qty, 2)
        wallet_available_inr = max(0.0, wallet_usdt(user_id) * usdt_rate())
        wallet_used_inr = min(wallet_available_inr, full_price_inr) if wallet_available_inr + 0.005 < full_price_inr else 0.0
        upi_due_inr = round(full_price_inr - wallet_used_inr, 2)
        if upi_due_inr < 0.01:
            await loading_msg.delete()
            await context.bot.send_message(chat_id=user_id, text="❌ Invalid checkout amount.")
            return
        if get_setting('deposit_mode', 'auto').lower() == 'manual':
            try:
                await loading_msg.delete()
            except Exception:
                pass
            await send_manual_checkout_qr(
                context, user_id, upi_due_inr,
                f"{prod_name} — {plan[1]} × {qty}", plan_id=plan_id,
                quantity=qty, discount=(float(coupon['discount']) if coupon else 0),
                coupon_code=(coupon.get('code', '') if coupon else ''))
            return
        required_usdt = round(upi_due_inr / usdt_rate(), 8)
        context.user_data['pending_upi_wallet_used'] = wallet_used_inr
        context.user_data['pending_upi_quantity'] = qty
        context.user_data['pending_upi_discount'] = float(coupon['discount']) if coupon else 0
        ok, info = await raise_payment_qr(
            context, user_id, required_usdt, 0, purpose='plan', plan_id=plan_id,
            label=f"{prod_name} ({plan[1]})", item_name=prod_name, plan_label=plan[1], price=upi_due_inr, wallet_used=wallet_used_inr, full_total=full_price_inr
        )
        try:
            await loading_msg.delete()
        except Exception:
            pass

        if coupon and False:  # Redeem only after verified delivery
            redeem_coupon_for_user(coupon['code'], user_id)
            coupon_row = get_coupon(coupon['code'])
            if coupon_row:
                await notify_admin_coupon_used(context, user_id, coupon_row)
            context.user_data.pop('order_coupon', None)

        if not ok:
            back_kb = InlineKeyboardMarkup([[button(back_btn_txt, "main_menu")]])
            if info == "PAYMENT_MAINTENANCE":
                await context.bot.send_message(chat_id=user_id, text=PAYMENT_MAINTENANCE_MSG, parse_mode="MarkdownV2", reply_markup=back_kb)
            elif info == "UPI_NOT_SET":
                await context.bot.send_message(chat_id=user_id, text="❌ *UPI Not Set\\!*\n\nPlease contact admin to enable payments\\.", parse_mode="MarkdownV2", reply_markup=back_kb)
            else:
                await context.bot.send_message(chat_id=user_id, text="❌ Payment QR generation failed. Please try again later.", reply_markup=back_kb)

    elif data.startswith("confirm_buy_"):
        plan_id = data.split("_", 2)[2]

        if user_id in PROCESSING_PURCHASES:
            await query.answer("⏳ Your purchase is already being processed, please wait...", show_alert=True)
            return
        PROCESSING_PURCHASES.add(user_id)

        try:
            await query.answer()
            try:
                await query.message.delete()
            except Exception:
                pass

            conn = get_db_conn()
            cursor = conn.cursor()
            cursor.execute("SELECT product_pid, duration, price, reseller_price FROM plans WHERE id = ?", (plan_id,))
            plan = cursor.fetchone()

            if not plan:
                await context.bot.send_message(
                    chat_id=user_id,
                    text="❌ This plan no longer exists.",
                    reply_markup=InlineKeyboardMarkup([[button(back_btn_txt, "main_menu")]])
                )
                return

            cursor.execute("SELECT name, is_maintenance FROM products WHERE pid = ?", (plan[0],))
            prod_row = cursor.fetchone()
            prod_name = prod_row[0] if prod_row else "Unknown Product"
            in_maint = prod_row and len(prod_row) > 1 and prod_row[1]

            if in_maint:
                text = f"🛠 *{md_escape(prod_name)}*\n\nThis product is in maintenance now\\. Please check back later\\."
                await context.bot.send_message(
                    chat_id=user_id,
                    text=text,
                    parse_mode="MarkdownV2",
                    reply_markup=InlineKeyboardMarkup([[button(back_btn_txt, "main_menu")]])
                )
                return

            cursor.execute("SELECT balance, is_reseller FROM users WHERE user_id = ?", (user_id,))
            b_row = cursor.fetchone()
            balance = b_row[0] if b_row and b_row[0] is not None else 0.0
            is_reseller = b_row[1] if b_row and b_row[1] is not None else 0

            cost = get_effective_price(user_id, plan_id, plan[2], plan[3], is_reseller, plan[0])

            coupon = context.user_data.get('order_coupon')
            coupon_discount = coupon['discount'] if coupon else 0
            final_cost = round(cost * (1 - coupon_discount / 100), 2) if coupon_discount else cost

            if balance < final_cost:
                await context.bot.send_message(
                    chat_id=user_id,
                    text="⚠️ Your balance is no longer sufficient\\. Please try again from *Shop Now*\\.",
                    parse_mode="MarkdownV2",
                    reply_markup=InlineKeyboardMarkup([[button(back_btn_txt, "main_menu")]])
                )
                return

            success, text, group_link, pid, prod_name2 = await finalize_purchase(context, user_id, plan_id, purchase_type="Manual/Balance", coupon_discount=coupon_discount)
            if success and coupon:
                redeem_coupon_for_user(coupon['code'], user_id)
                coupon_row = get_coupon(coupon['code'])
                if coupon_row:
                    await notify_admin_coupon_used(context, user_id, coupon_row)
                context.user_data.pop('order_coupon', None)
            # Use normal Markdown for the purchase receipt. If Telegram rejects
            # formatting, deliver_purchase_result() automatically retries plain text.
            await deliver_purchase_result(context, user_id, text, back_btn_txt, group_link, parse_mode="Markdown")
            if success and pid:
                try:
                    await deliver_product_apks(context, user_id, pid, prod_name2)
                except Exception as apk_error:
                    # APK delivery must not turn an already successful purchase
                    # into the generic purchase-failed message.
                    logging.error(f"APK delivery failed after successful purchase for user {user_id}: {apk_error}")
        except Exception as e:
            logging.error(f"Purchase confirmation failed for user {user_id}, plan {plan_id}: {e}")
            try:
                await context.bot.send_message(
                    chat_id=user_id,
                    text="⚠️ Something went wrong while completing your purchase. If your balance was deducted, please contact Admin Support.",
                    reply_markup=InlineKeyboardMarkup([[button(back_btn_txt, "main_menu")]])
                )
            except Exception:
                pass
        finally:
            PROCESSING_PURCHASES.discard(user_id)


# ============================================================
# ADMIN PANEL
# ============================================================
ADMIN_PANEL_TEXT = (
    '<tg-emoji emoji-id="5805553606635559688">🛡️</tg-emoji> <b>Admin Panel</b>\n\n'
    '<tg-emoji emoji-id="6030400221232501136">⚙️</tg-emoji> Control Your Bot Easily'
)

ADMIN_PANEL_EMOJIS = {
    'admin_menu_product':'5890925363067886150', 'admin_menu_reseller':'5778647930038653243',
    'admin_menu_balance':'5987583383021034169', 'admin_ai_support':'5881806211195605908',
    'admin_menu_pricing':'5920332557466997677', 'admin_menu_settings':'5904258298764334001',
    'admin_menu_additional':'6028435952299413210', 'admin_menu_extra':'5805550320985578625',
    'admin_menu_banmgmt':'5767288287001580715', 'admin_menu_adminmgmt':'5805553606635559688',
    'admin_menu_coupon':'6037397706505195857', 'admin_broadcast':'6039422865189638057',
    'admin_backup':'5890925363067886150', 'admin_restore':'6028115612163641653',
    'admin_menu_keys':'6005570495603282482', 'admin_set_payment':'5116648080787112958',
}

ADMIN_MENU_KEYS = (
    "product", "keys", "pricing", "coupon",
    "balance", "reseller", "additional", "extra", "settings",
    "adminmgmt", "banmgmt",
)

BROADCAST_ADMIN_PANEL_TEXT = (
    "🛡️ **ADMIN PANEL (Limited)**\n"
    "━━━━━━━━━━━━━━━━━━━━\n\n"
    "📢 You have **Broadcast-only** access.\n\n"
    "👇 Tap Broadcast to send a message to all users."
)


def get_admin_panel_markup(user_id=None):
    entries = [
        ('🤖 Child Bot Manager','admin_child_manager'),
        ('Manage Product','admin_menu_product'), ('Keys Management','admin_menu_keys'),
        ('Reseller Management','admin_menu_reseller'), ('Balance Management','admin_menu_balance'),
        ('AI Support','admin_ai_support'), ('Pricing Management','admin_menu_pricing'),
        ('Settings','admin_menu_settings'), ('Additional Features','admin_menu_additional'),
        ('Deposit Bonus','admin_deposit_bonus'),
        ('Extra Features','admin_menu_extra'), ('Ban Management','admin_menu_banmgmt'),
        ('Admin Management','admin_menu_adminmgmt'), ('Coupon Management','admin_menu_coupon'),
        ('Broadcast','admin_broadcast'), ('Payment Settings','admin_set_payment'),
        ('Pending Tickets','admin_ticket_page_0'), ('Backup','admin_backup'), ('Restore','admin_restore'),
    ]
    if user_id is not None and not is_main_admin(user_id):
        entries = [e for e in entries if e[1] not in ('admin_menu_adminmgmt', 'admin_child_manager')]
    if IS_CHILD_BOT:  # a child bot can never create child bots
        entries = [e for e in entries if e[1] != 'admin_child_manager']
    rows = []
    for i in range(0, len(entries), 2):
        row = []
        for label, cb in entries[i:i+2]:
            row.append(button(label, cb))
        rows.append(row)
    rows.append([button('Back To Main Menu','main_menu')])
    return rows


def get_broadcast_admin_panel_markup():
    return [
        [button("📢 Broadcast", "admin_broadcast")],
        [button("🔙 Back To Main Menu", "main_menu")],
    ]


_ADMIN_TEXT_EMOJI = {
    '📦': '5890925363067886150', '🔑': '6005570495603282482',
    '💲': '5920332557466997677', '🎁': '6030822047150512346',
    '🎟️': '5987802868734760945', '💳': '5116648080787112958',
    '👥': '5778647930038653243', '➕': '6183945817460580876',
    '✨': '6037397706505195857', '⚙️': '5904258298764334001',
    '🛡️': '5805553606635559688', '🚫': '5767288287001580715',
    '👇': '5963087934696459905', '📊': '6183460383076917284',
    '👑': '5778647930038653243', '🎰': '5436223446092634865',
    '💰': '5987583383021034169', '🎫': '6032636795387121097',
}

def premium_admin_submenu_text(text):
    if not premium_enabled():
        return text
    # Existing admin submenus use legacy Markdown bold. Convert only these
    # known strings to HTML, preserving dynamic values and line breaks.
    result = html.escape(text).replace('**', '<b>')
    parts = result.split('<b>')
    if len(parts) > 1:
        result = ''.join(('</b>' if i % 2 == 0 and i else '<b>') + part
                         if i else part for i, part in enumerate(parts))
    for emoji, emoji_id in _ADMIN_TEXT_EMOJI.items():
        result = result.replace(emoji, f'<tg-emoji emoji-id="{emoji_id}">{emoji}</tg-emoji>')
    return result

def build_admin_submenu(menu_key):
    buttons = []
    sep = "━━━━━━━━━━━━━━━━━━━━"

    if menu_key == "product":
        text = (f"📦 **MANAGE PRODUCT** 📦\n{sep}\n\n"
                "Manage your products and their plans here.\n\n👇 Choose an option:")
        buttons = [
            ("➕ Add Product", "admin_add_prod"),
            ("🗑️ Remove Product", "admin_rem_prod"),
            ("➕ Add Plan", "admin_add_plan"),
            ("🗑️ Remove Plan", "admin_rem_plan"),
            ("✏️ Edit Plan Info", "admin_edit_plan_info"),
            *(([ ("🔗 Set Plan Variant ID", "admin_plan_variant") ]) if not os.getenv("STORE_CHILD_BOT") else []),
            ("✏️ Rename Product", "admin_change_name"),
            ("🆔 Change PID", "admin_change_pid"),
            ("↕️ Line Up Products", "admin_lineup_prod"),
            *([("📥 Import From Main Bot", "admin_import_main")] if IS_CHILD_BOT else []),
        ]

    elif menu_key == "keys":
        text = (f"🔑 **KEYS MANAGEMENT** 🔑\n{sep}\n\n"
                "Manage your local key stock here.\n\n👇 Choose an option:")
        buttons = [
            ("🔑 Add Keys", "admin_add_keys"),
            ("🗑️ Remove Keys", "admin_rem_keys"),
            ("🔍 Check Keys Stock", "admin_check_keys"),
        ]

    elif menu_key == "pricing":
        offer_pct = get_global_offer_percent()
        offer_info = f"🎁 **Current All Users Offer:** {offer_pct}% OFF\n\n" if offer_pct > 0 else ""
        text = (f"💲 **PRICING MANAGEMENT** 💲\n{sep}\n\n"
                f"{offer_info}"
                "Set product prices, reseller prices and product offers here.\n\n👇 Choose an option:")
        buttons = [
            ("💲 Change Product Price", "admin_change_price"),
            ("⚙️ Set Plan Reseller Price", "admin_set_reseller_price"),
            ("💎 Set Upgrade Price", "admin_set_upgrade_price"),
            ("📋 See All Prices", "admin_view_all_prices"),
            ("🎁 Get All Users Offer", "admin_set_global_offer"),
            ("🎯 Product Offer", "admin_prod_offer"),
            ("💵 Set Custom Price", "admin_set_custom_price"),
            ("🗑️ Remove Custom Price", "admin_rem_custom_price"),
            ("🔎 Search User Pricing", "admin_search_user_pricing"),
        ]

    elif menu_key == "coupon":
        try:
            s = get_spin_settings()
            better = round(max(0.0, 100 - s['coup_chance'] - s['bal_chance']), 2)
            odds = (
                f"🎰 **Lucky Spin Odds:** Coupon {s['coup_chance']}% | Balance {s['bal_chance']}% | Better Luck {better}%\n"
                f"💰 Balance Range: ₹{s['bal_min']} – ₹{s['bal_max']}\n"
                f"🎫 Coupon Range: {s['coup_min']}% – {s['coup_max']}%\n\n"
            )
        except Exception:
            odds = ""
        text = (f"🎟️ **COUPON MANAGEMENT** 🎟️\n{sep}\n\n"
                f"{odds}"
                "Manage coupons and Lucky Spin (balance/coupon) settings here.\n\n👇 Choose an option:")
        buttons = [
            ("🎟️ Create Coupon", "admin_create_coupon"),
            ("📋 View Coupons", "admin_view_coupons"),
            ("🚫 Deactivate / Activate Coupon", "admin_coupon_toggle_list"),
            ("🗑 Remove Coupon", "admin_coupon_remove_list"),
            ("🎰 Spin Balance Range", "admin_set_spin_balance"),
            ("🎰 Spin Coupon Range", "admin_set_spin_coupon"),
            ("🎰 Spin Chances", "admin_set_spin_chance"),
        ]

    elif menu_key == "balance":
        text = (f"💳 **BALANCE MANAGEMENT** 💳\n{sep}\n\n"
                "Manage user wallet balances here.\n\n👇 Choose an option:")
        buttons = [
            ("➕ Add Balance", "admin_add_bal"),
            ("➖ Remove Balance", "admin_rem_bal"),
            ("🔍 Check Balance", "admin_check_bal"),
        ]

    elif menu_key == "reseller":
        text = (f"👥 **RESELLER MANAGEMENT** 👥\n{sep}\n\n"
                "Manage resellers here.\n\n👇 Choose an option:")
        buttons = [
            ("➕ Add Reseller", "admin_add_reseller"),
            ("➖ Remove Reseller", "admin_rem_reseller"),
            ("👥 My Resellers", "admin_my_resellers"),
        ]

    elif menu_key == "additional":
        text = (f"➕ **ADDITIONAL FEATURES** ➕\n{sep}\n\n"
                "Extra product options.\n\n👇 Choose an option:")
        buttons = [
            ("🔗 Product Deep Links", "admin_prod_links"),
            
            ("📥 Set APKs on Product", "admin_set_prod_apks"),
            ("🎥 Set Product Video", "admin_set_prod_video"),
            ("✨ Set Emoji", "admin_set_product_emoji"),
            ("📱 Get All Num", "admin_get_all_num"),
        ]

    elif menu_key == "extra":
        maint_on = is_bot_maintenance()
        reseller_on = is_reseller_enabled()
        all_reseller_on = is_all_reseller_price()
        text = (f"✨ **EXTRA FEATURES** ✨\n{sep}\n\n"
                "Stats, maintenance and reseller toggles.\n\n👇 Choose an option:")
        buttons = [
            ("📊 Bot Stats", "admin_bot_stats"),
            ("🧾 Check All Payments", "admin_check_payments"),
            ("🛠 Bot Maintenance: ON" if maint_on else "✅ Bot Maintenance: OFF",
             "admin_toggle_maintenance"),
            ("🛠 Maintenance Mode", "admin_maintenance_prod"),
            ("📦 Stock Out Product / Plan", "admin_stock_out_products"),
            ("🙈 Product Emojis: HIDDEN" if get_setting("hide_product_emojis", "0") == "1" else "🎨 Product Emojis: ORIGINAL", "admin_toggle_product_emojis"),
            ("🌍 All User Reseller Price: ON" if all_reseller_on else "🌍 All User Reseller Price: OFF",
             "admin_toggle_all_reseller"),
            ("🎁 Free Reseller: ON" if is_free_reseller() else "🎁 Free Reseller: OFF", "admin_toggle_free_reseller"),
            ("🌟 Reseller Menu: ON" if reseller_on else "🚫 Reseller Menu: OFF",
             "admin_toggle_reseller_menu"),
        ]

    elif menu_key == "settings":
        text = (f"⚙️ **SETTINGS** ⚙️\n{sep}\n\n"
                "👇 Choose an option:")
        buttons = [
            ("🏪 Change Store Name", "admin_brand_store"),
            *([] if IS_CHILD_BOT else [("💰 Check API Balances", "admin_api_balances_live")]),
            
            ("💾 Auto Backup: " + ("ON" if auto_backup_enabled() else "OFF"), "admin_auto_backup_toggle"),
            ("⏱ Auto Backup Time", "admin_backup_schedule"),
            ("🎨 Color Manager", "admin_color_manager"),
            ("🤖 Bot Username", "admin_brand_username"),
            *(([("⚡ API Management", "admin_my_apis")]) if not os.getenv("STORE_CHILD_BOT") else []),
            ("✨ Bot Premium: ON" if premium_enabled() else "⚪ Bot Premium: OFF", "admin_toggle_bot_premium"),
            ("🎨 Button Colors: ON" if get_setting('button_colors', '1') == '1' else "⚪ Button Colors: OFF", "admin_toggle_button_colors"),
            ("🛍 Shop Layout: " + ("Line By Line" if get_setting("shop_product_layout", "zigzag") == "line" else "Zig Zag"), "admin_shop_layout"),
            
            
            ("🤖 Set AI API Key", "admin_set_ai_key"),
            ("🎬 Set HowToVideo", "admin_set_how_video"),
            ("☎️ Set Support Link", "admin_set_support_uname"),
            
        ]

    elif menu_key == "adminmgmt":
        cursor = get_db_conn().cursor()
        cursor.execute("SELECT COUNT(*) FROM admins")
        count = (cursor.fetchone() or [0])[0] or 0
        text = (
            f"🛡️ **ADMIN MANAGEMENT** 🛡️\n"
            f"{sep}\n\n"
            f"👑 **Main Admin (You):** Full access\n"
            f"🛡️ **Additional Admins:** {count} (full access)\n\n"
            f"Admins have full management access. The owner account cannot be removed.\n\n"
            f"👇 Choose an option:"
        )
        buttons = [
            ("➕ Add Admin", "admin_add_admin"),
            ("➖ Remove Admin", "admin_rem_admin"),
            ("📋 Check Admins", "admin_check_admins"),
        ]

    # ===== Ban Management submenu =====
    elif menu_key == "banmgmt":
        banned_count = len(get_all_banned_users())
        text = (
            f"🚫 **BAN MANAGEMENT** 🚫\n"
            f"{sep}\n\n"
            f"📊 **Banned Users:** {banned_count}\n\n"
            f"Manage banned users here. Banned users cannot use the bot at all — "
            f"they are notified when banned/unbanned.\n\n"
            f"👇 Choose an option:"
        )
        buttons = [
            ("🔨 Ban User", "admin_ban_user"),
            ("✅ Unban User", "admin_unban_user"),
            ("📋 Check Ban List", "admin_check_ban_list"),
            ("📄 Export Ban List", "admin_export_ban_list"),
        ]

    else:
        return ADMIN_PANEL_TEXT, get_admin_panel_markup()

    # Telegram legacy Markdown uses single asterisks for bold.
    # Double asterisks in submenu headings caused BadRequest parsing failures.
    text = text.replace("**", "*")
    keyboard = zigzag_rows(buttons)
    # Admin submenu action icons are selected by callback and action label.
    keyboard.append([back_button("admin_main_panel", "Back To Admin Panel")])
    return premium_admin_submenu_text(text), keyboard


def render_admin_view(context, user_id=None):
    menu = None
    try:
        menu = context.user_data.get('admin_menu')
    except Exception:
        menu = None
    if menu in ADMIN_MENU_KEYS:
        return build_admin_submenu(menu)
    return ADMIN_PANEL_TEXT, get_admin_panel_markup(user_id)


async def admin_panel(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user_id = update.effective_user.id

    if is_any_admin(user_id):
        context.user_data.pop('admin_menu', None)
        context.user_data['state'] = None
        keyboard = get_admin_panel_markup(user_id)
        await update.message.reply_text(ADMIN_PANEL_TEXT, parse_mode="HTML",
                                        reply_markup=InlineKeyboardMarkup(keyboard))
        return

    return


async def reopen_admin_panel(update: Update, context: ContextTypes.DEFAULT_TYPE, confirm_msg: str = None):
    """Safely reopen the admin panel from either a message or callback query."""
    user_id = update.effective_user.id if update.effective_user else 0
    query = update.callback_query

    if is_any_admin(user_id):
        text, keyboard = render_admin_view(context, user_id)
        markup = InlineKeyboardMarkup(keyboard)
        if query and query.message:
            if confirm_msg:
                text = f"{confirm_msg}\n\n{text}"
            try:
                await query.edit_message_text(text, parse_mode="HTML" if (text == ADMIN_PANEL_TEXT or "<tg-emoji" in text) else "Markdown", reply_markup=markup)
            except Exception as exc:
                if "not modified" not in str(exc).lower():
                    logging.warning("Could not edit admin panel message: %s", exc)
                    if query.message:
                        await query.message.reply_text(text, parse_mode="HTML" if (text == ADMIN_PANEL_TEXT or "<tg-emoji" in text) else "Markdown", reply_markup=markup)
        elif update.effective_message:
            if confirm_msg:
                await update.effective_message.reply_text(confirm_msg, parse_mode="Markdown")
            await update.effective_message.reply_text(text, parse_mode="HTML" if (text == ADMIN_PANEL_TEXT or "<tg-emoji" in text) else "Markdown", reply_markup=markup)


async def refresh_admin_panel(context: ContextTypes.DEFAULT_TYPE, query, message_text=None):
    """Edit the same admin message, with safe fallbacks for Bot API incompatibilities."""
    text, keyboard = render_admin_view(context, query.from_user.id)
    if message_text is not None:
        text = message_text
    mode = "HTML" if (text == ADMIN_PANEL_TEXT or "<tg-emoji" in text) else "Markdown"
    plain_rows = []
    for row in keyboard:
        plain_rows.append([
            InlineKeyboardButton(text=item.text, callback_data=item.callback_data)
            if item.callback_data else InlineKeyboardButton(text=item.text, url=item.url)
            for item in row
        ])
    attempts = [
        (text, mode, InlineKeyboardMarkup(keyboard)),
        (text, mode, InlineKeyboardMarkup(plain_rows)),
        (re.sub(r"<[^>]+>", "", text).replace("*", ""), None, InlineKeyboardMarkup(plain_rows)),
    ]
    for body, parse_mode, markup in attempts:
        try:
            await query.edit_message_text(body, parse_mode=parse_mode, reply_markup=markup)
            return
        except Exception as exc:
            if "not modified" in str(exc).lower():
                return
            logging.warning("Admin menu edit retry: %s", exc, exc_info=True)
    # Last resort: keep navigation accessible even if the original message is not editable.
    try:
        await query.message.reply_text(attempts[-1][0], reply_markup=attempts[-1][2])
    except Exception:
        logging.exception("Admin menu could not be delivered")


async def safe_edit_message_text(query, text, parse_mode=None, reply_markup=None):
    try:
        await query.edit_message_text(text, parse_mode=parse_mode, reply_markup=reply_markup)
    except Exception as e:
        if "not modified" in str(e).lower():
            try:
                await query.answer("✅ Already up to date.")
            except Exception:
                pass
        else:
            logging.error(f"safe_edit_message_text failed: {e}")
            try:
                await query.answer("⚠️ Failed to refresh, try again.", show_alert=True)
            except Exception:
                pass


def build_product_offer_screen(pid):
    """Returns (text, keyboard) for a single product's offer screen."""
    conn = get_db_conn()
    cursor = conn.cursor()
    cursor.execute("SELECT name FROM products WHERE pid = ?", (pid,))
    row = cursor.fetchone()
    pname = escape_markdown(row[0]) if row else escape_markdown(pid)
    pct, target = get_product_offer(pid)

    if pct > 0:
        status = f"✅ **Active:** {fmt_pct(pct)}% OFF → {OFFER_TARGET_LABELS[target]}"
        if target == "custom":
            uids = get_product_offer_custom_users(pid)
            shown = ", ".join(f"`{u}`" for u in uids[:30])
            more = f" …+{len(uids) - 30} more" if len(uids) > 30 else ""
            status += f"\n👥 **Custom Users ({len(uids)}):** {shown}{more}"
    else:
        status = "❌ **Active:** No offer on this product"

    text = (
        f"🎯 **PRODUCT OFFER — {pname}**\n"
        f"━━━━━━━━━━━━━━━━━━━━\n\n"
        f"🆔 **PID:** `{pid}`\n"
        f"{status}\n\n"
        f"👇 Choose who should get the discount on this product.\n"
        f"Only the selected group will see the offer price."
    )
    keyboard = [
        [button("👑 Reseller", "prodoffer_tgt_reseller"), button("👤 Users", "prodoffer_tgt_users")],
        [button("🎯 Custom Users", "prodoffer_tgt_custom"), button("🌍 All Users", "prodoffer_tgt_all")],
    ]
    if pct > 0:
        keyboard.append([button("❌ Remove Offer", "prodoffer_remove")])
    keyboard.append([back_button("admin_prod_offer")])
    return text, keyboard


def variant_id_conflict(plan_id, variant_id):
    """A remote variant may be reused within one product, not across products."""
    value = str(variant_id or '').strip()
    if not value:
        return None
    db = get_db_conn()
    return db.execute(
        "SELECT p.name, p.pid FROM plans a "
        "JOIN plans b ON b.id=? "
        "JOIN products p ON p.pid=a.product_pid "
        "WHERE TRIM(COALESCE(a.variant_id,''))=? "
        "AND a.product_pid<>b.product_pid LIMIT 1", (plan_id, value)
    ).fetchone()


async def render_variant_picker(query, plan_id, page=0, force=False):
    """Paginated catalog list; tap an item to select it (🔘 = selected)."""
    conn = get_db_conn()
    row = conn.execute(
        "SELECT products.name, plans.duration, COALESCE(plans.variant_id, '') "
        "FROM plans JOIN products ON plans.product_pid = products.pid WHERE plans.id = ?", (plan_id,)
    ).fetchone()
    if not row:
        await safe_edit_message_text(query, "❌ Plan not found.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
        return
    current = str(row[2] or "").strip()
    head = (
        "🔗 SET VARIANT ID\n━━━━━━━━━━━━━━━━━━━━\n"
        f"📦 {row[0]} — {row[1]}\n"
        f"🆔 Current: {('#' + current) if current else 'Not set'}\n\n"
    )
    tail_kb = [
        [button("✍️ Enter ID Manually", f"admin_pv_man_{plan_id}"), button("🗑 Clear", f"admin_pv_clr_{plan_id}")],
        [back_button("admin_plan_variant")],
    ]
    try:
        await query.edit_message_text("⏳ Loading catalog...")
    except Exception:
        pass
    try:
        ok, items = await asyncio.wait_for(get_api_catalog(force), timeout=15)
    except asyncio.TimeoutError:
        ok, items = False, "API catalog timed out. Tap Enter ID Manually."
    except Exception as exc:
        logging.exception("Variant catalog failed")
        ok, items = False, f"Catalog error: {type(exc).__name__}. Tap Enter ID Manually."
    if ok and not isinstance(items, list):
        ok, items = False, "Unexpected API catalog response. Enter ID Manually."
    if not ok:
        await safe_edit_message_text(query, head + f"❌ {items}", reply_markup=InlineKeyboardMarkup(tail_kb))
        return
    per = 10
    pages = max(1, (len(items) + per - 1) // per)
    page = max(0, min(int(page), pages - 1))
    kb = []
    for it in items[page * per:(page + 1) * per]:
        mark = "🔘" if it["id"] == current else "⚪"
        price = f" (₹{it['price']:.2f})" if it["price"] is not None else ""
        kb.append([button(f"{mark} #{it['id']} · {it['name']}{price}"[:64], f"admin_pv_set_{plan_id}_{it['id']}_{page}",
                          style="success" if it["id"] == current else "primary")])
    nav = []
    if page > 0:
        nav.append(button("⬅️ Prev", f"admin_pv_pg_{plan_id}_{page - 1}"))
    nav.append(button(f"{page + 1}/{pages}", f"admin_pv_pg_{plan_id}_{page}"))
    if page < pages - 1:
        nav.append(button("Next ➡️", f"admin_pv_pg_{plan_id}_{page + 1}"))
    kb.append(nav)
    kb.append([button("🔄 Refresh Catalog", f"admin_pv_rf_{plan_id}_{page}")])
    kb.extend(tail_kb)
    await safe_edit_message_text(
        query, head + f"Tap a product to select it ({len(items)} in catalog):",
        reply_markup=InlineKeyboardMarkup(kb)
    )


async def ticket_reply_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Dedicated ticket handler, independent of admin menu routing."""
    query = update.callback_query
    if not is_main_admin(query.from_user.id):
        await query.answer("Only the owner can reply to tickets.", show_alert=True)
        return
    ticket_id = (query.data or "")[len("ticket_reply_"):]
    row = get_db_conn().execute(
        "SELECT user_id FROM tickets WHERE ticket_id=?", (ticket_id,)
    ).fetchone()
    if not row:
        await query.answer("Ticket not found in this bot database.", show_alert=True)
        return
    context.user_data.update(state="WAIT_TICKET_REPLY", reply_ticket_id=ticket_id,
                             reply_user_id=int(row[0]))
    await query.answer("Reply mode activated")
    msg = (f'{custom_emoji("5775937998948404844", "💬")} <b>REPLY TO TICKET</b>\n'
           '━━━━━━━━━━━━━━━━━━━━\n'
           f'{custom_emoji("5123359615727174427", "🎫")} <b>Ticket ID:</b> <code>{html.escape(ticket_id)}</code>\n'
           f'{custom_emoji("5985433648810171091", "👤")} <b>User ID:</b> <code>{row[0]}</code>\n'
           '━━━━━━━━━━━━━━━━━━━━\n\n'
           f'{custom_emoji("6008104758236156926", "✍️")} <b>Send your reply now</b>\n'
           'Your next text, photo, video, voice or document will be sent directly to this user.\n\n'
           '🔒 <i>Only this ticket’s user will receive your reply.</i>')
    kb = InlineKeyboardMarkup([[button("❌ Cancel", "admin_cancel_flow")]])
    try:
        await query.edit_message_text(msg, parse_mode="HTML", reply_markup=kb)
    except Exception:
        logging.exception("Ticket reply prompt edit failed; sending new prompt")
        await context.bot.send_message(chat_id=query.from_user.id, text=msg,
                                       parse_mode="HTML", reply_markup=kb)


async def send_manual_checkout_qr(context, user_id, amount, purpose_text="Wallet deposit",
                                  plan_id=None, quantity=1, discount=0.0, coupon_code=""):
    """Show the configured manual QR and collect a payment screenshot."""
    amount = round(float(amount), 2)
    qr_id = (get_setting('manual_deposit_qr', '') or '').strip()
    if amount < 1:
        await context.bot.send_message(user_id, "The payment amount is invalid. Please reopen checkout.")
        return False
    if not qr_id:
        await context.bot.send_message(
            user_id,
            "⚠️ Manual payment QR is not configured. Please contact the admin.",
            parse_mode='HTML')
        return False
    context.user_data['deposit_amount'] = amount
    context.user_data['manual_checkout_purpose'] = str(purpose_text)
    context.user_data['manual_checkout_plan_id'] = int(plan_id) if plan_id is not None else None
    context.user_data['manual_checkout_quantity'] = max(1, min(20, int(quantity or 1)))
    context.user_data['manual_checkout_discount'] = float(discount or 0)
    context.user_data['manual_checkout_coupon_code'] = str(coupon_code or '')
    context.user_data['state'] = 'WAIT_MANUAL_DEPOSIT_SCREENSHOT' 
    caption = (
        f"{custom_emoji('5974217466270716579','💳')} <b>MANUAL UPI PAYMENT</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{custom_emoji('6030822047150512346','💵')} <b>Amount to Pay:</b> ₹{amount:.2f}\n\n"
        f"{custom_emoji('6030822047150512346','🛍️')} <b>For:</b> {html.escape(str(purpose_text))}\n\n"
        f"{custom_emoji('5933624480520736900','🇬🇧')} <b>ENGLISH INSTRUCTIONS</b>\n\n"
        f"{custom_emoji('5211001739116821449','1️⃣')} Scan this QR and pay the exact amount.\n\n"
        f"{custom_emoji('6201692742586738060','2️⃣')} Take a clear payment screenshot.\n\n"
        f"{custom_emoji('6201923889136672650','3️⃣')} Upload the screenshot here in this bot.\n\n"
        f"{custom_emoji('6145295789015964970','🇮🇳')} <b>हिंदी निर्देश</b>\n\n"
        f"{custom_emoji('5211001739116821449','1️⃣')} QR स्कैन करके सही अमाउंट पे करें।\n\n"
        f"{custom_emoji('6201692742586738060','2️⃣')} पेमेंट का साफ स्क्रीनशॉट लें।\n\n"
        f"{custom_emoji('6201923889136672650','3️⃣')} स्क्रीनशॉट इसी बॉट में अपलोड करें।\n\n"
        f"{custom_emoji('6181503089170719301','🛡️')} Admin will verify the payment and credit your wallet after approval.\n\n"
        f"{custom_emoji('6181503089170719301','🛡️')} एडमिन पेमेंट चेक करके अप्रूवल के बाद आपका वॉलेट क्रेडिट करेगा।\n\n"
        f"{custom_emoji('5985346521103604145','⚠️')} <b>Do not upload edited or reused screenshots.</b>"
    )
    try:
        await context.bot.send_photo(user_id, photo=qr_id, caption=caption, parse_mode='HTML')
        await context.bot.send_message(
            user_id,
            UPLOAD_SCREENSHOT_TEXT(amount),
            parse_mode='HTML',
            reply_markup=InlineKeyboardMarkup([[button("❌ Cancel", "main_menu", style="danger")]]))
        return True
    except Exception:
        logging.exception("Manual checkout QR send failed for user %s", user_id)
        context.user_data['state'] = None
        await context.bot.send_message(user_id, "❌ Could not display the manual QR. Please contact admin.")
        return False


# ============================================================
# BINANCE PAY (USDT) - customer pays on Binance and uploads a screenshot.
# The admin receives username, amount, ID, wallet and screenshot, then
# adds / sets the wallet balance directly (no approve / reject buttons).
# ============================================================
BINANCE_EMOJI_ID = '5217811903685865303'
_BIN_PRESETS = (1, 2, 5, 10, 20, 50)


def get_binance_id():
    return (get_setting('binance_id', '') or '').strip()


def binance_enabled():
    return (get_setting('binance_enabled', '1') or '1').strip() == '1'


def binance_available():
    return binance_enabled() and bool(get_binance_id())


def get_binance_rate():
    """INR value of 1 USDT for Binance payments (admin-set; falls back to the wallet rate)."""
    try:
        val = float(get_setting('binance_rate', '') or 0)
    except (TypeError, ValueError):
        val = 0.0
    if not (val > 0):
        val = usdt_rate()
    return max(0.01, val)


def binance_usdt_for_inr(inr):
    """USDT needed to cover an INR amount (rounded UP to 2 decimals)."""
    units = round(float(inr) / get_binance_rate(), 6)
    return max(0.01, _math.ceil(units * 100 - 1e-9) / 100)


def binance_button(text, callback_data, style=None):
    kwargs = {}
    if button_colors_enabled() and style:
        kwargs['style'] = style
    if premium_enabled():
        kwargs['icon_custom_emoji_id'] = BINANCE_EMOJI_ID
    label = text if premium_enabled() else '🟡 ' + text
    return InlineKeyboardButton(text=label, callback_data=callback_data, api_kwargs=kwargs)


def binance_amount_line(due_inr):
    """One info line for order screens (HTML)."""
    try:
        due = float(due_inr)
    except (TypeError, ValueError):
        return ''
    if not binance_available() or due < 0.01:
        return ''
    return (f"{custom_emoji(BINANCE_EMOJI_ID, '🟡')} <b>Binance Amount:</b> "
            f"{binance_usdt_for_inr(due):.2f} USDT (₹{get_binance_rate():.2f} per 1 USDT)\n")


def binance_pay_row(plan_id, due_inr):
    try:
        due = float(due_inr)
    except (TypeError, ValueError):
        return []
    if not binance_available() or due < 0.01:
        return []
    return [binance_button(f"Pay via Binance — {binance_usdt_for_inr(due):.2f} USDT",
                           f"order_pay_binance_{plan_id}", style="primary")]


def build_binance_amount_menu():
    ce = custom_emoji
    text = (
        f"{ce(BINANCE_EMOJI_ID, '🟡')} <b>PAY WITH BINANCE</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{ce('5974217466270716579', '💱')} <b>Rate:</b> ₹{get_binance_rate():.2f} per 1 USDT\n\n"
        f"{ce('5987583383021034169', '💵')} Choose how many USDT you want to deposit, or enter a custom amount.\n\n"
        f"{ce('6181503089170719301', '🛡')} Your wallet is credited after the admin verifies your payment."
    )
    rows, row = [], []
    for v in _BIN_PRESETS:
        row.append(button(f"{v} USDT", f"binamt_{v}", style="success"))
        if len(row) == 3:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    rows.append([button("✍️ Custom Amount (USDT)", "binamt_custom", style="primary")])
    rows.append([button("Back", "user_add_balance", style="danger")])
    return text, InlineKeyboardMarkup(rows)


def build_binance_payment_screen(context, usdt_amount, purpose='Wallet deposit', due_inr=None):
    """Prepare the payment instructions and put the user in screenshot-upload mode."""
    ce = custom_emoji
    usdt_amount = round(float(usdt_amount), 2)
    rate = get_binance_rate()
    inr_value = round(usdt_amount * rate, 2)
    bid = get_binance_id()
    ud = context.user_data
    ud['binance_usdt'] = usdt_amount
    ud['binance_rate'] = rate
    ud['binance_inr'] = inr_value
    ud['binance_purpose'] = str(purpose or 'Wallet deposit')
    ud['state'] = 'WAIT_BINANCE_SCREENSHOT'
    lines = [
        f"{ce(BINANCE_EMOJI_ID, '🟡')} <b>PAY WITH BINANCE</b>",
        "━━━━━━━━━━━━━━━━━━━━", "",
        f"{ce('5987583383021034169', '💵')} <b>Amount to Send:</b> {usdt_amount:.2f} USDT",
        f"{ce('5974217466270716579', '💱')} <b>Rate:</b> ₹{rate:.2f} per 1 USDT",
        f"{ce('5807461353799030682', '💼')} <b>Wallet Credit:</b> ₹{inr_value:.2f}",
    ]
    if due_inr is not None:
        lines.append(f"{ce('5956561916573782596', '🧾')} <b>Order Amount Due:</b> ₹{float(due_inr):.2f}")
    lines += [
        f"{ce('5956561916573782596', '🛍')} <b>For:</b> {html.escape(str(purpose))}", "",
        f"{ce(BINANCE_EMOJI_ID, '🆔')} <b>Binance ID:</b> <code>{html.escape(bid)}</code>", "",
        f"{ce('5211001739116821449', '1️⃣')} Open Binance and send exactly <b>{usdt_amount:.2f} USDT</b> to the Binance ID above.",
        f"{ce('6201692742586738060', '2️⃣')} Take a clear screenshot of the successful payment.",
        f"{ce('6201923889136672650', '3️⃣')} Upload the screenshot here in this chat.", "",
        f"{ce('5116093437300442328', '📤')} <b>Upload your payment screenshot now.</b>", "",
        f"{ce('6181503089170719301', '🛡')} The admin will verify your payment and add the balance to your wallet.",
        f"{ce('5985346521103604145', '⚠️')} <b>Do not upload edited or reused screenshots.</b>",
    ]
    markup = InlineKeyboardMarkup([[button("❌ Cancel", "main_menu", style="danger")]])
    return "\n".join(lines), markup


def binance_admin_keyboard(dep_id):
    return InlineKeyboardMarkup([[
        button("➕ Add Balance", f"admin_binadd_{dep_id}", style="success"),
        button("✏️ Set Balance", f"admin_binset_{dep_id}", style="primary"),
    ]])


def build_binance_admin_caption(dep_id, note=''):
    conn = get_db_conn()
    row = conn.execute(
        "SELECT user_id,usdt_amount,rate,inr_value,binance_id,purpose FROM binance_deposits WHERE deposit_id=?",
        (dep_id,)).fetchone()
    if not row:
        return "Request not found."
    uid, usdt, rate, inr, bid, purpose = int(row[0]), float(row[1]), float(row[2]), float(row[3]), row[4], row[5]
    u = conn.execute("SELECT username,full_name FROM users WHERE user_id=?", (uid,)).fetchone()
    name = html.escape(str(u[1])) if u and u[1] else 'N/A'
    uname = ('@' + html.escape(str(u[0]))) if u and u[0] else 'N/A'
    stamp = datetime.now(timezone(timedelta(hours=5, minutes=30))).strftime('%d-%m-%Y %I:%M:%S %p')
    ce = custom_emoji
    cap = (
        f"{ce(BINANCE_EMOJI_ID, '🟡')} <b>NEW BINANCE PAYMENT</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{ce('5985433648810171091', '👤')} <b>Name:</b> {name}\n"
        f"{ce('5879501875341955281', '🔗')} <b>Username:</b> {uname}\n"
        f"{ce('6247031650018927149', '🆔')} <b>User ID:</b> <code>{uid}</code>\n\n"
        f"{ce('5987583383021034169', '💵')} <b>Amount Paid:</b> {usdt:.2f} USDT\n"
        f"{ce('5974217466270716579', '💱')} <b>Rate:</b> ₹{rate:.2f} per 1 USDT\n"
        f"{ce('5987583383021034169', '💰')} <b>Value:</b> ₹{inr:.2f}\n"
        f"{ce('5956561916573782596', '🛍')} <b>Purpose:</b> {html.escape(str(purpose or 'Wallet deposit'))}\n"
        f"{ce(BINANCE_EMOJI_ID, '🆔')} <b>Binance ID:</b> <code>{html.escape(str(bid or ''))}</code>\n"
        f"{ce('5807461353799030682', '💼')} <b>Current Wallet:</b> ₹{wallet_inr(uid):.2f}\n"
        f"{ce('5843799474362652262', '🕒')} <b>Time:</b> {stamp} IST\n"
        f"{ce('6247031650018927149', '🧾')} <b>Request:</b> <code>{html.escape(dep_id)}</code>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
    )
    if note:
        cap += note
    else:
        cap += f"{ce('5985346521103604145', '⚠️')} Check the screenshot, then use a button below to update the wallet."
    return cap


async def submit_binance_screenshot(update, context):
    msg = update.message
    if msg is None:
        return
    ce = custom_emoji
    ud = context.user_data
    user = update.effective_user
    user_id = user.id
    cancel_kb = InlineKeyboardMarkup([[button("❌ Cancel", "main_menu", style="danger")]])
    if not msg.photo:
        await msg.reply_text(
            f"{ce('5116093437300442328', '📸')} Please upload your payment screenshot as a <b>photo</b>.",
            parse_mode='HTML', reply_markup=cancel_kb)
        return
    usdt = float(ud.get('binance_usdt') or 0)
    if usdt <= 0:
        ud['state'] = None
        await msg.reply_text("❌ Session expired. Please open Add Balance and start again.")
        return
    photo = msg.photo[-1]
    uniq = str(getattr(photo, 'file_unique_id', '') or '')
    conn = get_db_conn()
    if uniq and conn.execute("SELECT 1 FROM binance_deposits WHERE file_unique_id=?", (uniq,)).fetchone():
        await msg.reply_text(
            f"{ce('5985346521103604145', '⚠️')} <b>This screenshot was already submitted.</b>\n"
            "Please upload the screenshot of your new payment.",
            parse_mode='HTML', reply_markup=cancel_kb)
        return
    rate = float(ud.get('binance_rate') or get_binance_rate())
    inr_value = float(ud.get('binance_inr') or round(usdt * rate, 2))
    purpose = str(ud.get('binance_purpose') or 'Wallet deposit')
    dep_id = "BN-" + uuid.uuid4().hex[:12].upper()
    with DB_LOCK:
        conn.execute(
            "INSERT INTO binance_deposits(deposit_id,user_id,usdt_amount,rate,inr_value,binance_id,purpose,"
            "screenshot_file_id,file_unique_id) VALUES(?,?,?,?,?,?,?,?,?)",
            (dep_id, user_id, usdt, rate, inr_value, get_binance_id(), purpose, photo.file_id, uniq))
        conn.commit()
    for k in ('binance_usdt', 'binance_rate', 'binance_inr', 'binance_purpose'):
        ud.pop(k, None)
    ud['state'] = None
    try:
        await context.bot.send_photo(
            ADMIN_ID, photo=photo.file_id, caption=build_binance_admin_caption(dep_id),
            parse_mode='HTML', reply_markup=binance_admin_keyboard(dep_id))
    except Exception:
        logging.exception("Binance payment admin notification failed")
        await msg.reply_text(
            f"{ce('5985346521103604145', '⚠️')} Your screenshot was saved, but the admin could not be notified. "
            f"Please contact support with request ID <code>{dep_id}</code>.", parse_mode='HTML')
        return
    await msg.reply_text(
        f"{ce('5776375003280838798', '✅')} <b>SCREENSHOT SUBMITTED SUCCESSFULLY!</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{ce('5987583383021034169', '💵')} <b>Amount:</b> {usdt:.2f} USDT\n"
        f"{ce('6247031650018927149', '🧾')} <b>Request:</b> <code>{dep_id}</code>\n\n"
        f"{ce('6181503089170719301', '🛡')} The admin will verify your payment and add the balance to your wallet shortly.",
        parse_mode='HTML',
        reply_markup=InlineKeyboardMarkup([[button("Main Menu", "main_menu", style="primary")]]))


async def process_binance_credit(update, context):
    """Admin typed an INR amount after pressing Add Balance / Set Balance."""
    msg = update.message
    admin_id = update.effective_user.id
    if msg is None or not is_any_admin(admin_id):
        return
    ce = custom_emoji
    info = context.user_data.get('binance_credit') or {}
    dep_id, mode = info.get('dep'), info.get('mode')
    if not dep_id or mode not in ('add', 'set'):
        context.user_data['state'] = None
        await msg.reply_text("❌ Session expired. Open the payment message and tap the button again.")
        return
    raw = (msg.text or '').strip().replace(',', '').replace('₹', '')
    try:
        amt = float(raw)
        if not _math.isfinite(amt) or amt > 1000000 or (mode == 'add' and amt <= 0) or (mode == 'set' and amt < 0):
            raise ValueError
    except ValueError:
        await msg.reply_text("❌ Invalid amount. Send a number in INR, for example: 460",
                             reply_markup=cancel_button_keyboard())
        return
    row = get_db_conn().execute(
        "SELECT user_id,purpose FROM binance_deposits WHERE deposit_id=?", (dep_id,)).fetchone()
    if not row:
        context.user_data['state'] = None
        context.user_data.pop('binance_credit', None)
        await msg.reply_text("❌ Payment request not found.")
        return
    uid, purpose = int(row[0]), str(row[1] or 'Wallet deposit')
    try:
        with DB_LOCK:
            conn = get_db_conn()
            wallet_usdt(uid)  # moves any legacy INR balance into the wallet first
            before = wallet_inr(uid)
            units = round(amt / usdt_rate(), 8)
            with conn:
                if mode == 'set':
                    cur = conn.execute("UPDATE users SET usdt_balance=?, balance=0 WHERE user_id=?", (units, uid))
                else:
                    cur = conn.execute(
                        "UPDATE users SET usdt_balance=ROUND(COALESCE(usdt_balance,0)+?,8) WHERE user_id=?",
                        (units, uid))
                if cur.rowcount != 1:
                    raise ValueError("User not found in the bot database.")
            after = wallet_inr(uid)
            delta = round(after - before, 2)
            with conn:
                conn.execute(
                    "UPDATE binance_deposits SET status=?, credited_inr=COALESCE(credited_inr,0)+?, credited_by=?, "
                    "credited_at=CURRENT_TIMESTAMP WHERE deposit_id=?",
                    ('CREDITED' if mode == 'add' else 'BALANCE_SET', delta, admin_id, dep_id))
            if delta > 0:
                try:
                    with conn:
                        conn.execute(
                            "INSERT OR IGNORE INTO payments(order_id,user_id,amount,status,plan_id,purpose,provider,date) "
                            "VALUES(?,?,?,'SUCCESS',NULL,'balance','binance',CURRENT_TIMESTAMP)",
                            (dep_id, uid, delta))
                except Exception:
                    logging.exception("Could not log Binance payment row for %s", dep_id)
    except ValueError as exc:
        context.user_data['state'] = None
        context.user_data.pop('binance_credit', None)
        await msg.reply_text(f"❌ {html.escape(str(exc))}")
        return
    except Exception:
        logging.exception("Binance balance update failed for %s", dep_id)
        context.user_data['state'] = None
        context.user_data.pop('binance_credit', None)
        await msg.reply_text("❌ Balance update failed. Check the bot logs and try again.")
        return

    context.user_data['state'] = None
    context.user_data.pop('binance_credit', None)
    newly_reseller = False
    try:
        newly_reseller = auto_unlock_reseller(uid)
    except Exception:
        logging.exception("Reseller auto-unlock check failed")
    if newly_reseller:
        try:
            await notify_reseller_admin(context, uid)
            await context.bot.send_message(chat_id=uid, text=build_manual_reseller_upgrade_text(), parse_mode='HTML')
        except Exception:
            logging.exception("Reseller notification failed")

    stamp = datetime.now(timezone(timedelta(hours=5, minutes=30))).strftime('%d-%m-%Y %I:%M:%S %p')
    if mode == 'add':
        title = "BALANCE ADDED"
        amount_line = f"{ce('5987583383021034169', '💵')} <b>Amount Added:</b> ₹{delta:.2f}\n"
    else:
        title = "WALLET BALANCE UPDATED"
        amount_line = ""
    hint = ("Open the product again and pay with your wallet balance."
            if purpose != 'Wallet deposit' else "Send /start to shop now.")
    user_text = (
        f"{ce('5776375003280838798', '✅')} <b>{title}</b> {ce('5776375003280838798', '✅')}\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{amount_line}"
        f"{ce('5807461353799030682', '💼')} <b>Previous Wallet:</b> ₹{before:.2f}\n"
        f"{ce('5987583383021034169', '💰')} <b>New Wallet Balance:</b> ₹{after:.2f}\n"
        f"{ce('6247031650018927149', '🧾')} <b>Request:</b> <code>{html.escape(dep_id)}</code>\n"
        f"{ce('5843799474362652262', '🕒')} <b>Time:</b> {stamp} IST\n\n"
        f"{ce('6008104758236156926', '🛍')} {hint}"
    )
    user_notified = True
    try:
        await context.bot.send_message(uid, user_text, parse_mode='HTML')
    except Exception:
        user_notified = False
        logging.exception("Could not notify user %s about Binance balance update", uid)

    admin_note = (
        f"{ce('5776375003280838798', '✅')} <b>{'ADDED' if mode == 'add' else 'BALANCE SET'}</b> by admin "
        f"<code>{admin_id}</code>: "
        + (f"+₹{delta:.2f}" if mode == 'add' else f"wallet = ₹{after:.2f}")
        + f" ({stamp} IST)")
    if info.get('chat_id') and info.get('message_id'):
        try:
            await context.bot.edit_message_caption(
                chat_id=info['chat_id'], message_id=info['message_id'],
                caption=build_binance_admin_caption(dep_id, admin_note),
                parse_mode='HTML', reply_markup=binance_admin_keyboard(dep_id))
        except Exception:
            logging.debug("Could not refresh Binance admin caption", exc_info=True)
    await msg.reply_text(
        f"{ce('5776375003280838798', '✅')} <b>Wallet updated successfully!</b>\n\n"
        f"{ce('6247031650018927149', '🆔')} User: <code>{uid}</code>\n"
        + (f"{ce('5987583383021034169', '💵')} Added: <b>₹{delta:.2f}</b>\n" if mode == 'add' else "")
        + f"{ce('5807461353799030682', '💼')} Previous: <b>₹{before:.2f}</b>\n"
        f"{ce('5987583383021034169', '💰')} New Wallet: <b>₹{after:.2f}</b>"
        + ("" if user_notified else "\n\n⚠️ The user could not be notified (bot blocked?)."),
        parse_mode='HTML')


def build_payment_settings_view():
    """Return (html_text, InlineKeyboardMarkup) for the Payment Settings screen."""
    mode = (get_setting('deposit_mode', 'auto') or 'auto').lower()
    is_manual = (mode == 'manual')
    qr = get_setting('manual_deposit_qr', '')
    provider = get_payment_provider()
    maint = is_payment_maintenance()
    fampay_upi = get_fampay_upi() or 'Not Set'
    fampay_key = mask_secret(get_fampay_api_key())
    paytm_upi = get_paytm_upi() or 'Not Set'
    paytm_key = mask_secret(get_paytm_gateway_api_key())
    paytm_mid = mask_secret(get_paytm_merchant_id())
    paytm_mkey = mask_secret(get_paytm_merchant_key())
    esc = lambda v: html.escape(str(v))
    text = (
        f"{custom_emoji('5116648080787112958','💳')} <b>PAYMENT SETTINGS</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n\n"
        f"<b>Auto Deposit:</b> {'🔴 OFF' if is_manual else '🟢 ON'}\n"
        f"<b>Manual Deposit:</b> {'🟢 ON' if is_manual else '🔴 OFF'}\n"
        f"<b>Manual QR:</b> {'✅ Uploaded' if qr else '⚠️ Not Uploaded'}\n"
        f"<b>Payment Maintenance:</b> {'🛠 ON (payments blocked)' if maint else '✅ OFF (payments live)'}\n"
        f"<b>Active Auto Gateway:</b> {provider.upper()}\n\n"
        "<b>FAMPAY</b>\n"
        f"UPI ID: <code>{esc(fampay_upi)}</code>\n"
        f"API Key: <code>{esc(fampay_key)}</code>\n\n"
        "<b>PAYTM</b>\n"
        f"Merchant UPI ID: <code>{esc(paytm_upi)}</code>\n"
        f"Merchant ID: <code>{esc(paytm_mid)}</code>\n"
        f"Merchant Key: <code>{esc(paytm_mkey)}</code>\n"
        f"API Key: <code>{esc(paytm_key)}</code>\n\n"
        "<b>BINANCE</b>\n"
        f"Status: {'🟢 ON' if binance_enabled() else '🔴 OFF'}\n"
        f"Binance ID: <code>{esc(get_binance_id() or 'Not Set')}</code>\n"
        f"Rate: ₹{get_binance_rate():.2f} per 1 USDT\n\n"
        "🔵 <b>Auto:</b> selected gateway QR with automatic verification.\n"
        "🟢 <b>Manual:</b> manual QR + screenshot review by admin.\n"
        "Manual mode applies to Add Balance and UPI India product checkout."
    )
    keyboard = [
        [button('Auto: ' + ('OFF' if is_manual else 'ON') + ' (tap to ' + ('turn ON' if is_manual else 'turn OFF') + ')',
                'admin_toggle_auto', style='danger' if is_manual else 'success')],
        [button('Manual: ' + ('ON' if is_manual else 'OFF') + ' (tap to ' + ('turn OFF' if is_manual else 'turn ON') + ')',
                'admin_toggle_manual', style='success' if is_manual else 'danger')],
        [button('Payment Maintenance: ' + ('ON' if maint else 'OFF'),
                'admin_toggle_payment_maintenance', style='danger' if maint else 'success')],
        [button('Switch Auto Gateway: ' + provider.upper(), 'admin_switch_provider', style='primary')],
        [button('Set FamPay UPI ID', 'admin_input_upi'), button('Set FamPay API Key', 'admin_input_fampay_key')],
        [button('Set Paytm Merchant UPI', 'admin_input_paytm_upi'), button('Set Paytm Merchant ID', 'admin_input_paytm_mid')],
        [button('Set Paytm Merchant Key', 'admin_input_paytm_mkey'), button('Set Paytm API Key', 'admin_input_paytm_api_key')],
        [binance_button('Set Binance ID', 'admin_input_binance_id', style='success'),
         binance_button('Set Binance Rate', 'admin_input_binance_rate', style='primary')],
        [binance_button('Binance: ' + ('ON' if binance_enabled() else 'OFF') + ' (tap to ' + ('turn OFF' if binance_enabled() else 'turn ON') + ')',
                        'admin_toggle_binance', style='success' if binance_enabled() else 'danger')],
        [button('Set Manual QR', 'admin_set_manual_qr', style='success')],
        [back_button('admin_back_panel')],
    ]
    return text, InlineKeyboardMarkup(keyboard)


async def show_payment_settings(query):
    try:
        text, markup = build_payment_settings_view()
    except Exception:
        logging.exception("Payment settings view build failed")
        await query.message.reply_text("⚠️ Payment settings failed to load. Check the bot logs.")
        return
    try:
        await query.edit_message_text(text, parse_mode='HTML', reply_markup=markup)
    except BadRequest as exc:
        if "not modified" in str(exc).lower():
            return
        logging.warning("Could not edit payment settings message; sending a new screen: %s", exc)
        await query.message.reply_text(text, parse_mode='HTML', reply_markup=markup)
    except Exception:
        logging.exception("Payment settings screen update failed")
        await query.message.reply_text(text, parse_mode='HTML', reply_markup=markup)


async def finish_payment_input(update: Update, context: ContextTypes.DEFAULT_TYPE, confirm_msg: str, delete_input=True):
    """After an admin types a payment value: clear state, hide the secret, show Payment Settings."""
    context.user_data['state'] = None
    if delete_input:
        try:
            await update.message.delete()
        except Exception:
            logging.debug("Could not delete admin input message", exc_info=True)
    text, markup = build_payment_settings_view()
    await update.effective_message.reply_text(
        f"{html.escape(confirm_msg)}\n\n{text}", parse_mode='HTML', reply_markup=markup)


async def owner_balance_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not is_main_admin(update.effective_user.id):
        await update.message.reply_text("⛔ Owner only.")
        return
    await update.message.reply_text("⏳ Fetching KPPANEL balance...")
    ok, value = await asyncio.to_thread(_api_get_sync, "/balance")
    if not ok:
        await update.message.reply_text(f"❌ Balance unavailable: {str(value)[:250]}")
        return
    if isinstance(value, dict) and isinstance(value.get('data'), dict):
        value = value['data']
    if isinstance(value, dict):
        amount = value.get('balance', value.get('amount', 'N/A'))
        currency = value.get('currency', '$')
    else:
        amount, currency = value, '$'
    await update.message.reply_text(f"💰 KPPANEL API BALANCE\n━━━━━━━━━━━━━━━━━━━━\n💵 Available: {currency}{amount}")


def _ticket_list_markup(page=0):
    rows = get_db_conn().execute("SELECT t.ticket_id,t.status,u.full_name FROM tickets t LEFT JOIN users u ON u.user_id=t.user_id WHERE COALESCE(t.replied,0)=0 ORDER BY t.created_at DESC LIMIT 10 OFFSET ?", (page*10,)).fetchall()
    kb = [[button(f"🎫 {tid[:15]} · {(name or 'Unknown')[:18]} · {status}", f"admin_ticket_detail_{tid}")] for tid,status,name in rows]
    nav=[]
    if page: nav.append(button('⬅️ Previous',f'admin_ticket_page_{page-1}'))
    if len(rows)==10: nav.append(button('Next ➡️',f'admin_ticket_page_{page+1}'))
    if nav: kb.append(nav)
    pending_count = get_db_conn().execute("SELECT COUNT(*) FROM tickets WHERE COALESCE(replied,0)=0").fetchone()[0]
    if pending_count:
        kb.append([button(f'✅ Mark All Resolved ({pending_count})', 'admin_ticket_resolve_all', style='success')])
    kb.append([back_button('admin_main_panel')])
    return InlineKeyboardMarkup(kb)


def _product_lineup_keyboard(page=0, search_term=''):
    """Compact sortable product list with per-product up/down controls."""
    conn = get_db_conn()
    all_rows = conn.execute(
        "SELECT pid,name,sort_order FROM products ORDER BY sort_order,name"
    ).fetchall()
    if search_term:
        needle = str(search_term).casefold()
        indexed_rows = [(idx, row) for idx, row in enumerate(all_rows)
                        if needle in str(row[1] or '').casefold()]
    else:
        indexed_rows = list(enumerate(all_rows))
    total = len(indexed_rows)
    per_page = 8
    pages = max(1, (total + per_page - 1) // per_page)
    page = max(0, min(int(page), pages - 1))
    shown = indexed_rows[page * per_page:(page + 1) * per_page]
    kb = []
    for global_index, (pid, name, order) in shown:
        # Display the actual current position in the complete product list.
        kb.append([button(f"{global_index + 1}. {name}"[:55], f"lineup_info_{pid}")])
        arrows = []
        if global_index > 0:
            arrows.append(button('⬆️', f'lineup_up_{pid}'))
        if global_index < len(all_rows) - 1:
            arrows.append(button('⬇️', f'lineup_down_{pid}'))
        if arrows:
            kb.append(arrows)
    nav=[]
    if page > 0: nav.append(button('⬅️ Prev', f'lineup_page_{page-1}'))
    nav.append(button(f'{page+1}/{pages}', f'lineup_page_{page}'))
    if page < pages-1: nav.append(button('Next ➡️', f'lineup_page_{page+1}'))
    if nav: kb.append(nav)
    kb.append([button('🔎 Search Product Name', 'lineup_search')])
    if search_term: kb.append([button('✖️ Clear Search', 'lineup_clear_search')])
    kb.append([back_button('admin_back_panel')])
    return InlineKeyboardMarkup(kb), total, page, pages

def _history_time_ist(value):
    """SQLite history timestamps are UTC; display them in IST."""
    if not value:
        return 'N/A'
    try:
        raw = str(value).strip()
        dt = datetime.fromisoformat(raw.replace('Z', '+00:00'))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(timezone(timedelta(hours=5, minutes=30))).strftime('%d %b %Y, %I:%M %p IST')
    except (ValueError, TypeError, OverflowError):
        return str(value)


async def owner_tickets_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not is_main_admin(update.effective_user.id):
        await update.message.reply_text('⛔ Owner only.')
        return
    await update.message.reply_text('🎫 SUPPORT TICKETS\n━━━━━━━━━━━━━━━━━━━━\nSelect a ticket:',reply_markup=_ticket_list_markup())

def get_purchase_channel_id():
    return 0


def get_log_channel_id():
    return 0


def channel_settings_markup(kind):
    prefix = 'purchase' if kind == 'public' else 'private_log'
    rows = [
        [button('🆔 Set Channel ID', f'admin_channel_set_{kind}_id')],
        [button('🔗 Set Channel Link', f'admin_channel_set_{kind}_link')],
    ]
    if kind == 'public':
        rows += [[button('🖼 Set Photo (Gallery / Link)', 'admin_channel_set_public_photo')]]
    rows += [[button('♻️ Restore Code Defaults', f'admin_channel_reset_{kind}')],
             [back_button('admin_menu_settings')]]
    return InlineKeyboardMarkup(rows)


async def show_channel_settings(query, kind):
    prefix = 'purchase' if kind == 'public' else 'private_log'
    default_id = PURCHASE_GROUP_ID if kind == 'public' else GROUP_ID
    default_link = PAYMENT_PROOFS_LINK if kind == 'public' else GROUP_LINK
    cid = get_setting(prefix + '_channel_id', '') or str(default_id)
    link = get_setting(prefix + '_channel_link', '') or default_link
    title = 'PUBLIC PURCHASE CHANNEL' if kind == 'public' else 'PRIVATE ADMIN LOG CHANNEL'
    photo = (get_setting('purchase_photo_link', '') or GROUP_PROOF_PHOTO) if kind == 'public' else None
    msg = (f'📢 {title}\n━━━━━━━━━━━━━━━━━━━━\n'
           f'Channel ID: {cid}\nChannel Link: {link}\n')
    if photo is not None:
        msg += f'Photo: {photo[:150]}\n'
    msg += '\nIMPORTANT: You must add the bot as an admin in the channel with permission to post messages. For gallery photos, send an image directly to this bot.'
    await query.edit_message_text(msg, reply_markup=channel_settings_markup(kind), disable_web_page_preview=True)


_PAYMENT_ALERT_CALLBACKS = {
    "admin_deposit_mode_auto", "admin_deposit_mode_manual", "admin_toggle_auto", "admin_toggle_manual",
    "admin_toggle_payment_maintenance", "admin_switch_provider",
}


async def _safe_manualdep_alert(query, message):
    """Best-effort callback alert; the callback is acknowledged at handler entry."""
    try:
        await query.answer(message, show_alert=True)
    except Exception:
        # The callback was already acknowledged immediately; do not fail the
        # actual deposit operation just because a second popup is not possible.
        logging.debug("Manual deposit callback alert unavailable: %s", message, exc_info=True)


async def admin_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    user_id = query.from_user.id

    if not is_any_admin(user_id):
        # Never leave Telegram's callback spinner running for unauthorized users.
        try:
            await query.answer("Admin access required.", show_alert=True)
        except Exception:
            logging.debug("Could not answer unauthorized admin callback", exc_info=True)
        return

    data = query.data
    if (data in ("admin_menu_adminmgmt", "admin_add_admin", "admin_rem_admin", "admin_check_admins")
            or data.startswith("deladmin_")) and not is_main_admin(user_id):
        await query.answer("Only the owner can manage admins.", show_alert=True)
        return
    # Acknowledge immediately: approval may perform wallet/database work and
    # product fulfilment, which can exceed Telegram's callback-answer window.
    try:
        if data not in _PAYMENT_ALERT_CALLBACKS:
            await query.answer("Processing payment action..." if data.startswith("manualdep_") else "")
    except Exception:
        logging.debug("Callback was already answered or expired: %s", data, exc_info=True)

    if data in ("admin_deposit_mode_auto", "admin_deposit_mode_manual", "admin_toggle_auto", "admin_toggle_manual"):
        cur = (get_setting("deposit_mode", "auto") or "auto").lower()
        if data in ("admin_deposit_mode_auto", "admin_deposit_mode_manual"):
            mode = "auto" if data.endswith("_auto") else "manual"
        elif data == "admin_toggle_auto":
            mode = "manual" if cur == "auto" else "auto"      # Auto OFF => Manual ON
        else:
            mode = "auto" if cur == "manual" else "manual"    # Manual OFF => Auto ON
        set_setting("deposit_mode", mode)
        await _safe_manualdep_alert(query, f"✅ Auto {'ON' if mode == 'auto' else 'OFF'} | Manual {'ON' if mode == 'manual' else 'OFF'}")
        await show_payment_settings(query)
        return
    if data == "admin_input_binance_id":
        context.user_data['state'] = 'WAIT_BINANCE_ID'
        await query.edit_message_text(
            f"{custom_emoji(BINANCE_EMOJI_ID, '🟡')} <b>SET BINANCE ID</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"Current: <code>{html.escape(get_binance_id() or 'Not Set')}</code>\n\n"
            "Send the Binance ID that customers must pay to.\n"
            "(Send <code>clear</code> to remove it.)",
            parse_mode='HTML', reply_markup=cancel_button_keyboard())
        return
    if data == "admin_input_binance_rate":
        context.user_data['state'] = 'WAIT_BINANCE_RATE'
        await query.edit_message_text(
            f"{custom_emoji(BINANCE_EMOJI_ID, '🟡')} <b>SET BINANCE RATE</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"Current: ₹{get_binance_rate():.2f} per 1 USDT\n\n"
            "Send the INR value of 1 USDT.\n(Example: <code>92.5</code>)",
            parse_mode='HTML', reply_markup=cancel_button_keyboard())
        return
    if data == "admin_toggle_binance":
        set_setting('binance_enabled', '0' if binance_enabled() else '1')
        await show_payment_settings(query)
        return
    if data.startswith(("admin_binadd_", "admin_binset_")):
        mode = 'add' if data.startswith("admin_binadd_") else 'set'
        dep_id = data.split("_", 2)[2]
        brow = get_db_conn().execute(
            "SELECT user_id,usdt_amount,rate,inr_value FROM binance_deposits WHERE deposit_id=?", (dep_id,)).fetchone()
        if not brow:
            await _safe_manualdep_alert(query, "Payment request not found.")
            return
        buid, busdt, brate, binr = int(brow[0]), float(brow[1]), float(brow[2]), float(brow[3])
        context.user_data['state'] = 'WAIT_BINANCE_CREDIT'
        context.user_data['binance_credit'] = {
            'dep': dep_id, 'mode': mode,
            'chat_id': query.message.chat_id, 'message_id': query.message.message_id}
        if mode == 'add':
            head = f"{custom_emoji('5776375003280838798', '➕')} <b>ADD BALANCE</b>"
            ask = "Send the amount in INR to <b>ADD</b> to this user's wallet."
        else:
            head = f"{custom_emoji('5776375003280838798', '✏️')} <b>SET BALANCE</b>"
            ask = "Send the <b>NEW total</b> wallet balance in INR (it replaces the current balance)."
        await context.bot.send_message(
            query.message.chat_id,
            f"{head}\n━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{custom_emoji('6247031650018927149', '🆔')} User ID: <code>{buid}</code>\n"
            f"{custom_emoji('5987583383021034169', '💵')} Paid: {busdt:.2f} USDT (₹{brate:.2f} per 1 USDT)\n"
            f"{custom_emoji('5807461353799030682', '💼')} Current Wallet: ₹{wallet_inr(buid):.2f}\n"
            f"{custom_emoji('5987583383021034169', '💰')} Suggested: <code>{binr:.2f}</code>\n\n"
            f"{ask}\n(Example: <code>{binr:.2f}</code>)",
            parse_mode='HTML', reply_markup=cancel_button_keyboard())
        return
    if data == "admin_set_manual_qr":
        context.user_data["state"] = "WAIT_MANUAL_DEPOSIT_QR"
        await query.edit_message_text(
            "📷 <b>UPLOAD MANUAL DEPOSIT QR</b>\n━━━━━━━━━━━━━━━━━━━━\n\n"
            "Send the QR image as a photo in this chat. This image will be shown to customers in Manual Deposit.",
            parse_mode="HTML", reply_markup=cancel_button_keyboard())
        return
    if data.startswith("manualdep_"):
        parts = data.split("_", 2)
        if len(parts) != 3:
            await _safe_manualdep_alert(query, "Invalid deposit request.")
            return
        action, deposit_id = parts[1], parts[2]
        row = get_db_conn().execute(
            "SELECT user_id,amount,status,plan_id,purchase_quantity,purchase_discount,coupon_code,purpose FROM manual_deposits WHERE deposit_id=?", (deposit_id,)
        ).fetchone()
        if not row:
            await _safe_manualdep_alert(query, "Deposit request not found.")
            return
        uid, amount, status = int(row[0]), float(row[1]), str(row[2]).upper()
        manual_plan_id = row[3] if len(row) > 3 else None
        manual_qty = int(row[4] or 1) if len(row) > 4 else 1
        manual_discount = float(row[5] or 0) if len(row) > 5 else 0.0
        manual_coupon = str(row[6] or '') if len(row) > 6 else ''
        manual_purpose = str(row[7] or 'Wallet deposit') if len(row) > 7 else 'Wallet deposit'
        if action == "recheck":
            if status == "PENDING":
                try:
                    await context.bot.send_message(
                        uid,
                        f"{custom_emoji('6181503089170719301','🛡️')} <b>PAYMENT VERIFICATION PENDING</b>\n"
                        "━━━━━━━━━━━━━━━━━━━━\n\n"
                        f"{custom_emoji('6030822047150512346','💵')} Amount: ₹{amount:.2f}\n\n"
                        "Your screenshot has been received. The admin is still verifying your payment.\n\n"
                        "आपका स्क्रीनशॉट मिल गया है। एडमिन अभी पेमेंट चेक कर रहा है।\n\n"
                        f"{custom_emoji('6247031650018927149','🧾')} Request: <code>{html.escape(deposit_id)}</code>",
                        parse_mode="HTML")
                except Exception:
                    logging.exception("Could not send manual deposit recheck notice to %s", uid)
                await _safe_manualdep_alert(query, "Still pending. Customer has been notified.")
            else:
                await _safe_manualdep_alert(query, f"Request status: {status}")
            return
        if action not in ("approve", "reject"):
            await _safe_manualdep_alert(query, "Unknown deposit action.")
            return
        if status != "PENDING":
            await _safe_manualdep_alert(query, f"Already reviewed: {status}.")
            return

        if action == "approve":
            try:
                with DB_LOCK:
                    conn = get_db_conn()
                    conn.execute("BEGIN IMMEDIATE")
                    current = conn.execute(
                        "SELECT user_id,amount,status,plan_id,purchase_quantity,purchase_discount,coupon_code,purpose FROM manual_deposits WHERE deposit_id=?", (deposit_id,)
                    ).fetchone()
                    if not current or str(current[2]).upper() != "PENDING":
                        conn.rollback()
                        await _safe_manualdep_alert(query, "This request was already reviewed.")
                        return
                    uid, amount = int(current[0]), float(current[1])
                    manual_plan_id = current[3] if len(current) > 3 else None
                    manual_qty = int(current[4] or 1) if len(current) > 4 else 1
                    manual_discount = float(current[5] or 0) if len(current) > 5 else 0.0
                    manual_coupon = str(current[6] or '') if len(current) > 6 else ''
                    manual_purpose = str(current[7] or 'Wallet deposit') if len(current) > 7 else 'Wallet deposit'
                    before = wallet_inr(uid)
                    credit_units = round(amount / usdt_rate(), 8)
                    updated = conn.execute(
                        "UPDATE users SET usdt_balance=COALESCE(usdt_balance,0)+? WHERE user_id=?",
                        (credit_units, uid)
                    ).rowcount
                    if updated != 1:
                        conn.rollback()
                        await _safe_manualdep_alert(query, "User wallet not found. No credit was made.")
                        return
                    after = wallet_inr(uid)
                    conn.execute(
                        "UPDATE manual_deposits SET status='SUCCESS', reviewed_at=CURRENT_TIMESTAMP, reviewed_by=? "
                        "WHERE deposit_id=? AND status='PENDING'", (user_id, deposit_id)
                    )
                    if conn.execute("SELECT changes()").fetchone()[0] != 1:
                        conn.rollback()
                        await _safe_manualdep_alert(query, "Request status changed; no credit was made.")
                        return
                    conn.execute(
                        "INSERT OR IGNORE INTO payments(order_id,user_id,amount,status,plan_id,purpose,provider,date) "
                        "VALUES(?,?,?,'SUCCESS',?,?, 'manual',CURRENT_TIMESTAMP)",
                        (deposit_id, uid, amount, manual_plan_id, ('plan' if manual_plan_id else 'balance'))
                    )
                    conn.commit()
            except Exception:
                try: get_db_conn().rollback()
                except Exception: pass
                logging.exception("Manual deposit approval failed for %s", deposit_id)
                await _safe_manualdep_alert(query, "Credit failed. No approval notification sent; check logs and retry.")
                return

            userrow = get_db_conn().execute(
                "SELECT username,full_name FROM users WHERE user_id=?", (uid,)
            ).fetchone()
            uname = ("@" + userrow[0]) if userrow and userrow[0] else "N/A"
            name = userrow[1] if userrow and userrow[1] else "N/A"
            stamp = datetime.now(timezone(timedelta(hours=5, minutes=30))).strftime('%d-%m-%Y %I:%M:%S %p')
            try:
                await context.bot.send_message(
                    uid,
                    f"{custom_emoji('5776375003280838798','✅')} <b>DEPOSIT APPROVED &amp; WALLET CREDITED</b>\n"
                    "━━━━━━━━━━━━━━━━━━━━\n\n"
                    f"{custom_emoji('6030822047150512346','💵')} Amount Added: ₹{amount:.2f}\n\n"
                    f"{custom_emoji('5807461353799030682','💼')} Previous Wallet: ₹{before:.2f}\n\n"
                    f"{custom_emoji('5987583383021034169','💰')} New Wallet Balance: ₹{after:.2f}\n\n"
                    + ("Your product order is now being processed.\n\n" if manual_plan_id else "You can now return to the product and complete your purchase.\n\n")
                    + ("अब आपका प्रोडक्ट ऑर्डर प्रोसेस किया जा रहा है।\n\n" if manual_plan_id else "अब प्रोडक्ट पर वापस जाकर खरीदारी पूरी करें।\n\n")
                    + f"{custom_emoji('6247031650018927149','🧾')} Request: <code>{html.escape(deposit_id)}</code>\n\n"
                    f"{custom_emoji('5807461353799030682','🕒')} Time: {stamp} IST",
                    parse_mode="HTML")
            except Exception:
                logging.exception("Wallet credited, but customer approval notification failed for %s", uid)
            purchase_note = "Wallet deposit credited."
            if manual_plan_id:
                try:
                    order_ok, order_result, order_group, order_pid, order_product = await finalize_bulk_purchase(
                        context, uid, manual_plan_id, manual_qty,
                        purchase_type='Manual UPI', discount=manual_discount)
                    if order_ok:
                        await deliver_purchase_result(context, uid, order_result, group_link=order_group)
                        if order_pid:
                            await deliver_product_apks(context, uid, order_pid, order_product)
                        if manual_coupon:
                            redeem_coupon_for_user(manual_coupon, uid)
                        purchase_note = "Product order delivered after manual payment approval."
                    else:
                        purchase_note = "Payment approved and wallet credited, but product delivery failed: " + str(order_result)[:180]
                        await context.bot.send_message(
                            uid,
                            "⚠️ Payment was approved and your wallet was credited, but the product could not be delivered automatically. Your balance is safe. Please contact support with request ID " + deposit_id,
                            parse_mode='HTML')
                except Exception:
                    logging.exception("Manual payment approved but product fulfilment failed for %s", deposit_id)
                    purchase_note = "Wallet credited; automatic product fulfilment needs admin review."
                    try:
                        await context.bot.send_message(uid, "⚠️ Payment approved and wallet credited, but automatic product delivery needs admin review. Your balance is safe. Request: " + deposit_id)
                    except Exception:
                        pass
            admin_caption = (
                f"{custom_emoji('5776375003280838798','✅')} <b>MANUAL DEPOSIT APPROVED</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n\n"
                f"{custom_emoji('5985433648810171091','👤')} Name: {html.escape(str(name))}\n\n"
                f"{custom_emoji('5879501875341955281','🔗')} Username: {html.escape(uname)}\n\n"
                f"{custom_emoji('6247031650018927149','🆔')} User ID: <code>{uid}</code>\n\n"
                f"{custom_emoji('6030822047150512346','💵')} Amount: ₹{amount:.2f}\n\n"
                f"{custom_emoji('5807461353799030682','💼')} Before: ₹{before:.2f}\n\n"
                f"{custom_emoji('5987583383021034169','💰')} After Credit: ₹{after:.2f}\n\n"
                f"{custom_emoji('6247031650018927149','🧾')} Request: <code>{html.escape(deposit_id)}</code>\n\n"
                f"{custom_emoji('6030822047150512346','🛍️')} Purpose: {html.escape(manual_purpose)}\n\n"
                f"{custom_emoji('6030822047150512346','📦')} Result: {html.escape(purchase_note)}\n\n"
                f"{custom_emoji('5807461353799030682','🕒')} Reviewed: {stamp} IST"
            )
            try:
                await query.edit_message_caption(caption=admin_caption, parse_mode="HTML", reply_markup=None)
            except Exception:
                try:
                    await query.edit_message_text(admin_caption, parse_mode="HTML", reply_markup=None)
                except Exception:
                    logging.exception("Could not update approved manual deposit admin message")
            await _safe_manualdep_alert(query, "Approved. Wallet credited and customer notified.")
            return

        if action == "reject":
            with DB_LOCK:
                conn = get_db_conn()
                changed = conn.execute(
                    "UPDATE manual_deposits SET status='REJECTED', reviewed_at=CURRENT_TIMESTAMP, reviewed_by=? "
                    "WHERE deposit_id=? AND status='PENDING'", (user_id, deposit_id)
                ).rowcount
                conn.commit()
            if changed != 1:
                await _safe_manualdep_alert(query, "This request was already reviewed.")
                return
            try:
                await context.bot.send_message(
                    uid,
                    f"{custom_emoji('5985346521103604145','❌')} <b>MANUAL DEPOSIT DECLINED</b>\n"
                    "━━━━━━━━━━━━━━━━━━━━\n\n"
                    f"{custom_emoji('6030822047150512346','💵')} Amount: ₹{amount:.2f}\n\n"
                    "Your screenshot was declined by the admin. Please contact support if you believe this is a mistake.\n\n"
                    "आपका स्क्रीनशॉट एडमिन ने अस्वीकार कर दिया है। सहायता के लिए सपोर्ट से संपर्क करें।",
                    parse_mode="HTML")
            except Exception:
                logging.exception("Could not notify rejected manual deposit customer")
            try:
                await query.edit_message_caption(
                    caption=f"{custom_emoji('5985346521103604145','❌')} <b>MANUAL DEPOSIT REJECTED</b>\n\n"
                            f"{custom_emoji('6247031650018927149','🆔')} User ID: <code>{uid}</code>\n\n"
                            f"{custom_emoji('6030822047150512346','💵')} Amount: ₹{amount:.2f}\n\n"
                            f"{custom_emoji('6247031650018927149','🧾')} Request: <code>{html.escape(deposit_id)}</code>",
                    parse_mode="HTML", reply_markup=None)
            except Exception:
                logging.exception("Could not update rejected manual deposit admin message")
            await _safe_manualdep_alert(query, "Rejected. Customer has been notified.")
            return

    if data == "admin_auto_backup_toggle":
        enabled = not auto_backup_enabled()
        set_setting("auto_backup_enabled", "1" if enabled else "0")
        if enabled:
            set_setting("auto_backup_last_success", "0")
            schedule_automatic_backups(context.application)
            message = "✅ Automatic backup is ON. First backup will start shortly."
        else:
            task = context.application.bot_data.get("_automatic_backup_task")
            if task is not None and not task.done():
                task.cancel()
            context.application.bot_data["_automatic_backup_task"] = None
            message = "⏸ Automatic backup is OFF. No scheduled backup will be created or sent."
        context.user_data["admin_menu"] = "settings"
        await reopen_admin_panel(update, context, message)
        return

    if data == "admin_color_manager":
        rows = [
            [button("🏠 Customize Main Menu Buttons", "admin_color_menu_buttons")],
            [button("📦 Customize Each Product", "admin_color_products")],
            [button("⏱ Plan Buttons (Default)", "admin_color_cycle_plan")],
            [button("🎬 Gameplay Buttons (Default)", "admin_color_cycle_gameplay")],
            [back_button("admin_menu_settings")],
        ]
        await query.edit_message_text(
            "🎨 BUTTON COLOR MANAGER\n━━━━━━━━━━━━━━━━━━━━\n"
            "Set a separate color for every main-menu button and every product.\n"
            "Blue = PRIMARY | Green = SUCCESS | Red = DANGER",
            reply_markup=InlineKeyboardMarkup(rows))
        return

    if data == "admin_color_menu_buttons":
        rows = []
        for action, title in _COLOR_ACTION_LABELS.items():
            current = get_setting("button_color_action_" + action, "")
            if not current:
                current = get_setting("button_color_menu", "success")
            rows.append([button(f"{title}: {current.upper()}  ↻ Change", "admin_color_action_" + action)])
        rows.append([back_button("admin_color_manager")])
        await query.edit_message_text(
            "🏠 MAIN MENU BUTTON COLORS\n━━━━━━━━━━━━━━━━━━━━\n"
            "Change one button at a time. Other buttons will stay unchanged.\n"
            "PRIMARY = Blue | SUCCESS = Green | DANGER = Red",
            reply_markup=InlineKeyboardMarkup(rows))
        return

    if data == "admin_color_products":
        product_rows = get_db_conn().execute("SELECT pid,name FROM products ORDER BY sort_order,name").fetchall()
        rows = []
        for pid, pname in product_rows:
            current = get_setting("button_color_product_" + str(pid), "")
            if not current:
                current = get_setting("button_color_product", "success")
            rows.append([button(f"{str(pname)[:38]}: {current.upper()}  ↻", "admin_cp_" + str(pid))])
        rows.append([back_button("admin_color_manager")])
        await query.edit_message_text(
            "📦 PRODUCT BUTTON COLORS\n━━━━━━━━━━━━━━━━━━━━\n"
            "Choose a product to change only its button color. Each product can have a different color.\n"
            "PRIMARY = Blue | SUCCESS = Green | DANGER = Red",
            reply_markup=InlineKeyboardMarkup(rows))
        return

    if data.startswith("admin_color_action_"):
        action = data[len("admin_color_action_"):]
        if action not in _COLOR_ACTION_LABELS:
            return
        key = "button_color_action_" + action
        palette = ("primary", "success", "danger")
        current = get_setting(key, get_setting("button_color_menu", "success"))
        next_color = palette[(palette.index(current) + 1) % len(palette)] if current in palette else "primary"
        set_setting(key, next_color)
        rows = []
        for act, title in _COLOR_ACTION_LABELS.items():
            selected = get_setting("button_color_action_" + act, "")
            if not selected:
                selected = get_setting("button_color_menu", "success")
            rows.append([button(f"{title}: {selected.upper()}  ↻ Change", "admin_color_action_" + act)])
        rows.append([back_button("admin_color_manager")])
        await query.edit_message_text(
            f"✅ {_COLOR_ACTION_LABELS[action]} button color set to {next_color.upper()}.\n"
            "Only this button was changed.",
            reply_markup=InlineKeyboardMarkup(rows))
        return

    if data.startswith("admin_cp_"):
        pid = data[len("admin_cp_"):]
        product = get_db_conn().execute("SELECT name FROM products WHERE pid=?", (pid,)).fetchone()
        if not product:
            await query.answer("Product not found.", show_alert=True)
            return
        key = "button_color_product_" + pid
        palette = ("primary", "success", "danger")
        current = get_setting(key, get_setting("button_color_product", "success"))
        next_color = palette[(palette.index(current) + 1) % len(palette)] if current in palette else "primary"
        set_setting(key, next_color)
        product_rows = get_db_conn().execute("SELECT pid,name FROM products ORDER BY sort_order,name").fetchall()
        rows = []
        for product_pid, pname in product_rows:
            selected = get_setting("button_color_product_" + str(product_pid),
                                   get_setting("button_color_product", "success"))
            rows.append([button(f"{str(pname)[:38]}: {selected.upper()}  ↻",
                                "admin_cp_" + str(product_pid))])
        rows.append([back_button("admin_color_manager")])
        await query.edit_message_text(
            f"✅ Product '{product[0]}' color set to {next_color.upper()}.\n"
            "Other product buttons are unchanged.",
            reply_markup=InlineKeyboardMarkup(rows))
        return

    if data.startswith("admin_color_cycle_"):
        category = data.rsplit("_", 1)[-1]
        if category not in ("plan", "gameplay"):
            return
        palette = ("primary", "success", "danger")
        key = "button_color_" + category
        current = get_setting(key, "success")
        next_color = palette[(palette.index(current) + 1) % len(palette)] if current in palette else "primary"
        set_setting(key, next_color)
        rows = [
            [button("🏠 Customize Main Menu Buttons", "admin_color_menu_buttons")],
            [button("📦 Customize Each Product", "admin_color_products")],
            [button("⏱ Plan Buttons: " + get_setting("button_color_plan", "success").upper() + " ↻", "admin_color_cycle_plan")],
            [button("🎬 Gameplay Buttons: " + get_setting("button_color_gameplay", "danger").upper() + " ↻", "admin_color_cycle_gameplay")],
            [back_button("admin_menu_settings")],
        ]
        await query.edit_message_text(
            f"✅ {category.title()} default button color: {next_color.upper()}",
            reply_markup=InlineKeyboardMarkup(rows))
        return

    if data in ('admin_channel_public', 'admin_channel_private') or data.startswith('admin_channel_set_') or data.startswith('admin_channel_reset_'):
        await query.answer("Group/channel notifications have been removed.", show_alert=True)
        return
    if data.startswith('admin_channel_set_'):
        parts = data[len('admin_channel_set_'):].split('_')
        kind = parts[0]
        field = parts[1] if len(parts) > 1 else ''
        if kind not in ('public', 'private') or field not in ('id', 'link', 'photo') or (field == 'photo' and kind != 'public'):
            return
        context.user_data['state'] = 'WAIT_CHANNEL_SETTING'
        context.user_data['channel_setting_kind'] = kind
        context.user_data['channel_setting_field'] = field
        prompt = ('Send a photo from your gallery or a direct image URL / Telegram public photo post link.'
                  if field == 'photo' else ('Send the numeric channel ID (example: -1001234567890).' if field == 'id' else 'Send the channel link (https://t.me/...).'))
        await query.edit_message_text(prompt + '\n\nIMPORTANT: Add the bot as an admin in the channel with permission to post messages.', reply_markup=InlineKeyboardMarkup([[back_button('admin_channel_' + kind)]]))
        return
    if data.startswith('admin_channel_reset_'):
        kind = data[len('admin_channel_reset_'):]
        if kind not in ('public', 'private'):
            return
        prefix = 'purchase' if kind == 'public' else 'private_log'
        for key in (prefix + '_channel_id', prefix + '_channel_link') + (('purchase_photo_link',) if kind == 'public' else ()):
            set_setting(key, '')
        await show_channel_settings(query, kind)
        return

    if data.startswith('admin_user_orders_'):
        parts = data.rsplit('_', 2)
        try:
            target_uid, page = int(parts[-2]), max(0, int(parts[-1]))
        except (ValueError, IndexError):
            await query.answer('Invalid order request', show_alert=True)
            return
        conn = get_db_conn()
        info = conn.execute('SELECT full_name, username, is_reseller FROM users WHERE user_id=?', (target_uid,)).fetchone()
        if not info:
            await query.edit_message_text('User not found.')
            return
        total = conn.execute('SELECT COUNT(*) FROM history WHERE user_id=?', (target_uid,)).fetchone()[0]
        rows = conn.execute('SELECT id,item_name,key_value,price,date,order_id,purchase_method FROM history WHERE user_id=? ORDER BY id DESC LIMIT 3 OFFSET ?', (target_uid, page*3)).fetchall()
        lines = [f"📦 <b>ORDER HISTORY</b> — {html.escape(str(info[0] or target_uid))}", '━━━━━━━━━━━━━━━━━━━━', f'🆔 User ID: <code>{target_uid}</code>', f"🏷 Account: {'💎 Reseller' if info[2] else '👤 User'}", f'💼 Current Balance: ₹{wallet_inr(target_uid):.2f}', f'📥 Today Deposit: ₹{today_deposit_inr(target_uid):.2f}', f'📊 Total Orders: {total}', f'📄 Page: {page+1}/{max(1,(total+2)//3)}', '━━━━━━━━━━━━━━━━━━━━', '']
        for hid, item, key, price, date, oid, method in rows:
            lines.extend([f'🧾 <b>{html.escape(str(oid or hid))}</b>', f'📦 {html.escape(str(item or "N/A"))}', f'💰 ₹{float(price or 0):.2f} • {html.escape(str(method or "Wallet"))}', f'🔑 Key: <code>{html.escape(str(key or "N/A")[:900])}</code>', f'🕒 {html.escape(_history_time_ist(date))}', '──────────────', ''])
        if not rows: lines.append('No orders found.')
        nav = []
        if page: nav.append(button('◀ Previous', f'admin_user_orders_{target_uid}_{page-1}'))
        if (page+1)*3 < total: nav.append(button('Next ▶', f'admin_user_orders_{target_uid}_{page+1}'))
        keyboard = ([nav] if nav else []) + [[button('🔙 Check Another User', 'admin_check_bal')]]
        await query.edit_message_text('\n'.join(lines)[:4000], parse_mode='HTML', reply_markup=InlineKeyboardMarkup(keyboard))
        return

    if data == 'admin_backup_schedule':
        hours = backup_interval_hours()
        rows = [[button(f"Every {h} Hour{'s' if h != 1 else ''}" + (" ✓" if h == hours else ""), f"admin_backup_interval_{h}") for h in pair] for pair in ((1, 3), (6, 12), (24,))]
        rows.append([back_button('admin_menu_settings')])
        await query.edit_message_text(f"💾 AUTO BACKUP SETTINGS\n━━━━━━━━━━━━━━━━━━━━\nCurrent interval: Every {hours} hour(s)\n\nA ZIP backup will be sent to the owner automatically. Choose a new interval:", reply_markup=InlineKeyboardMarkup(rows))
        return
    if data.startswith('admin_backup_interval_'):
        hours = int(data.rsplit('_', 1)[-1])
        if hours not in (1, 3, 6, 12, 24):
            return
        set_setting('auto_backup_interval_hours', str(hours))
        set_setting('auto_backup_last_success', str(time.time() - hours * 3600))
        if auto_backup_enabled():
            schedule_automatic_backups(context.application)
            detail = "A new ZIP backup will start shortly, then repeat at the selected interval."
        else:
            detail = "Saved only. Automatic backup is OFF, so no backup will be sent until you switch it ON."
        await query.edit_message_text(f"✅ Backup interval saved: every {hours} hour(s).\nTime zone: IST\n{detail}", reply_markup=InlineKeyboardMarkup([[button('Change Time', 'admin_backup_schedule')], [back_button('admin_menu_settings')]]))
        return
    if data == 'admin_ticket_resolve_all':
        if not is_main_admin(user_id):
            await query.edit_message_text('⛔ Only the owner can resolve all tickets.',
                                          reply_markup=InlineKeyboardMarkup([[back_button('admin_main_panel')]]))
            return
        with DB_LOCK:
            db = get_db_conn()
            cur = db.execute("UPDATE tickets SET status='resolved', replied=1 WHERE COALESCE(replied,0)=0")
            resolved_count = cur.rowcount
            db.commit()
        await query.edit_message_text(
            f"✅ MARKED ALL RESOLVED\n━━━━━━━━━━━━━━━━━━━━\n\n"
            f"🎫 Tickets resolved: {resolved_count}\n\nNo pending tickets remain.",
            reply_markup=InlineKeyboardMarkup([[button('🔄 Refresh Tickets', 'admin_ticket_page_0')],
                                               [back_button('admin_main_panel')]])
        )
        return
    if data == 'lineup_search':
        context.user_data['state'] = 'WAIT_PRODUCT_LINEUP_SEARCH'
        await query.edit_message_text('🔎 Send the product name to search.\n\nSend `all` to show every product.',
                                      parse_mode='Markdown', reply_markup=cancel_button_keyboard())
        return
    if data == 'lineup_clear_search':
        context.user_data['lineup_search'] = ''
        markup, total, page, pages = _product_lineup_keyboard(0, '')
        await query.edit_message_text('↕️ LINE UP PRODUCTS\nUse ⬆️ / ⬇️ to reorder products.', reply_markup=markup)
        return
    if data.startswith('lineup_page_'):
        page = max(0, int(data.rsplit('_', 1)[-1]))
        term = context.user_data.get('lineup_search', '')
        markup, total, page, pages = _product_lineup_keyboard(page, term)
        await query.edit_message_text(f'↕️ LINE UP PRODUCTS · {total} match(es)\nUse ⬆️ / ⬇️ to reorder.', reply_markup=markup)
        return
    if data.startswith('lineup_info_'):
        pid = data[len('lineup_info_'):]
        row = get_db_conn().execute('SELECT name,sort_order FROM products WHERE pid=?', (pid,)).fetchone()
        # The callback is already acknowledged by admin_callback's common handler.
        # Keep this button informational without sending a second callback answer.
        if not row:
            await query.edit_message_text('⚠️ Product not found. Please refresh Line Up Products.')
        return
    if data.startswith('lineup_up_') or data.startswith('lineup_down_'):
        move_up = data.startswith('lineup_up_')
        pid = data[len('lineup_up_'):] if move_up else data[len('lineup_down_'):]
        with DB_LOCK:
            db = get_db_conn()
            ordered = db.execute('SELECT pid FROM products ORDER BY sort_order,name').fetchall()
            pids = [r[0] for r in ordered]
            if pid not in pids:
                await query.answer('Product not found.', show_alert=True)
                return
            idx = pids.index(pid)
            other_idx = idx - 1 if move_up else idx + 1
            if 0 <= other_idx < len(pids):
                pids[idx], pids[other_idx] = pids[other_idx], pids[idx]
                db.executemany('UPDATE products SET sort_order=? WHERE pid=?', [(i, x) for i, x in enumerate(pids)])
                db.commit()
        term = context.user_data.get('lineup_search', '')
        markup, total, page, pages = _product_lineup_keyboard(0, term)
        await query.edit_message_text(f'↕️ LINE UP PRODUCTS · {total} match(es)\nMoved {"up" if move_up else "down"}.', reply_markup=markup)
        return
    if data.startswith('admin_ticket_page_'):
        page = max(0,int(data.rsplit('_',1)[-1]))
        await query.edit_message_text('🎫 SUPPORT TICKETS\n━━━━━━━━━━━━━━━━━━━━\nSelect a ticket:',reply_markup=_ticket_list_markup(page))
        return
    if data.startswith('admin_ticket_detail_'):
        tid = data[len('admin_ticket_detail_'):]
        row = get_db_conn().execute("SELECT t.ticket_id,t.user_id,t.status,t.created_at,u.full_name,u.username,u.is_reseller FROM tickets t LEFT JOIN users u ON t.user_id=u.user_id WHERE t.ticket_id=?",(tid,)).fetchone()
        if not row:
            await query.answer('Ticket not found',show_alert=True)
            return
        ticket_id,uid,status,created,name,username,reseller=row
        msg = ('🎫 TICKET DETAILS\n━━━━━━━━━━━━━━━━━━━━\n'
               f'Ticket ID: {ticket_id}\nName: {name or "Unknown"}\nUsername: @{username or "N/A"}\n'
               f'User ID: {uid}\nAccount: {"Reseller" if reseller else "User"}\nStatus: {status}\nCreated: {created}')
        await query.edit_message_text(msg,reply_markup=InlineKeyboardMarkup([[button('💬 Reply',f'ticket_reply_{ticket_id}')],[button('🔙 Tickets','admin_ticket_page_0')]]))
        original = get_db_conn().execute('SELECT message_id FROM tickets WHERE ticket_id=?', (tid,)).fetchone()
        if original and original[0]:
            try:
                await context.bot.copy_message(chat_id=query.from_user.id, from_chat_id=int(uid), message_id=int(original[0]))
            except Exception:
                await context.bot.send_message(query.from_user.id, '⚠️ Original attachment unavailable (older ticket or deleted message).')
        return
    if data.startswith("admin_api_") or data == "admin_my_apis":
        await generic_api_callback(update, context)
        return

    # Track the previous admin screen for nested Back buttons.
    if data == "admin_back_panel" and context.user_data.get("admin_nav_stack"):
        previous = context.user_data["admin_nav_stack"].pop()
        context.user_data["admin_menu"] = previous
    elif data.startswith("admin_menu_"):
        context.user_data["admin_nav_stack"] = []

    conn = get_db_conn()
    cursor = conn.cursor()

    if data == "admin_deposit_bonus":
        bonuses = conn.execute("SELECT amount_cents,bonus_cents FROM deposit_bonuses ORDER BY amount_cents").fetchall()
        listing = "\n".join(f"₹{a/100:.2f} → +₹{b/100:.2f}" for a,b in bonuses) or "No bonuses configured."
        await query.edit_message_text("🎁 DEPOSIT BONUS\n━━━━━━━━━━━━━━━━━━━━\n" + listing + "\n\nAdd: send amount and bonus, e.g. 100 20\nRemove: send remove 100", reply_markup=InlineKeyboardMarkup([[button("➕ Set / Remove Bonus", "admin_deposit_bonus_input")],[back_button("admin_main_panel")]]))
        return
    if data == "admin_deposit_bonus_input":
        context.user_data['state'] = 'WAIT_DEPOSIT_BONUS'
        await query.edit_message_text("🎁 Send: 100 20\nFor ₹100 deposit, credit ₹120 total.\n\nTo remove: remove 100", reply_markup=InlineKeyboardMarkup([[back_button("admin_deposit_bonus")]]))
        return
    if data == "admin_set_product_emoji":
        rows = conn.execute("SELECT pid,name,emoji_id FROM products ORDER BY sort_order,name").fetchall()
        kb = zigzag_rows([(("✨ " if r[2] else "➕ ") + r[1], "setemoji_" + r[0]) for r in rows])
        kb.append([back_button("admin_menu_additional")])
        await query.edit_message_text("✨ SET PRODUCT EMOJI\n━━━━━━━━━━━━━━━━━━━━\nSelect a product:", reply_markup=InlineKeyboardMarkup(kb))
        return
    if data.startswith("setemoji_"):
        pid = data[len("setemoji_"):]
        row = conn.execute("SELECT name,emoji_id FROM products WHERE pid=?", (pid,)).fetchone()
        if not row:
            await query.answer("Product not found", show_alert=True)
            return
        context.user_data['setemoji_pid'] = pid
        context.user_data['state'] = 'WAIT_PRODUCT_EMOJI_ID'
        await query.edit_message_text(
            "✨ SET PRODUCT EMOJI\n━━━━━━━━━━━━━━━━━━━━\nProduct: " + row[0] +
            "\nCurrent Emoji: " + ((row[1] or "Not set").removeprefix('unicode:')) +
            "\n\nSend either:\n• Custom Emoji ID (numbers)\n• Direct emoji (e.g. 🔥 or 💎)\n• clear to remove",
            reply_markup=InlineKeyboardMarkup([[back_button("admin_set_product_emoji")]]))
        return

    if data == 'admin_toggle_product_emojis':
        new_value = '0' if get_setting('hide_product_emojis', '0') == '1' else '1'
        set_setting('hide_product_emojis', new_value)
        context.user_data['admin_menu'] = 'extra'
        await refresh_admin_panel(context, query)
        return

    if data == 'admin_toggle_button_colors':
        new_value = '0' if get_setting('button_colors', '1') == '1' else '1'
        set_setting('button_colors', new_value)
        context.user_data['admin_menu'] = 'settings'
        await refresh_admin_panel(context, query)
        return

    if data == 'admin_toggle_bot_premium':
        new_value = '0' if premium_enabled() else '1'
        set_setting('bot_premium', new_value)
        context.user_data['admin_menu'] = 'settings'
        await refresh_admin_panel(context, query)
        return

    if data in ('admin_ai_price_save', 'admin_ai_price_cancel'):
        pending = context.user_data.pop('ai_pending_price', None)
        if data == 'admin_ai_price_cancel':
            await query.edit_message_text('❌ Price update cancelled.')
        elif not is_main_admin(user_id) or not pending:
            await query.edit_message_text('❌ No pending authorized price update.')
        else:
            pid, normal, reseller = pending
            with DB_LOCK:
                conn.execute('UPDATE plans SET usdt_price=?, reseller_usdt_price=? WHERE id=?', (normal, reseller, pid))
                conn.commit()
            await query.edit_message_text(f'✅ Prices updated!\nNormal: {normal:g} USDT\nReseller: {reseller:g} USDT')
        return

    if data == "admin_price_setup":
        products = conn.execute("SELECT pid,name FROM products ORDER BY sort_order,name").fetchall()
        kb = [[button(f"🔑 {name}"[:60], f"priceprod_{pid}")] for pid,name in products]
        kb.append([back_button("admin_menu_pricing")])
        await query.edit_message_text("🧮 PRODUCT PRICE SETUP\n\nSelect a product:", reply_markup=InlineKeyboardMarkup(kb))
        return
    if data.startswith("priceprod_"):
        pid = data[len("priceprod_"):]
        rows = conn.execute("SELECT id,duration FROM plans WHERE product_pid=? ORDER BY id", (pid,)).fetchall()
        kb = [[button(f"⏱ {duration}", f"priceplan_{plan_id}")] for plan_id,duration in rows]
        kb.append([back_button("admin_price_setup")])
        await query.edit_message_text("⏱ Select a plan:", reply_markup=InlineKeyboardMarkup(kb))
        return
    if data.startswith("priceplan_"):
        plan_id = int(data[len("priceplan_"):])
        row = conn.execute("SELECT x.name,p.duration,p.price,p.usdt_price,p.reseller_usdt_price FROM plans p JOIN products x ON x.pid=p.product_pid WHERE p.id=?", (plan_id,)).fetchone()
        if not row:
            await query.answer("Plan not found", show_alert=True)
            return
        context.user_data['price_setup_plan'] = plan_id
        context.user_data['state'] = 'WAIT_PRICE_SETUP_PAIR'
        await query.edit_message_text(
            f"📦 {row[0]}\n⏱ {row[1]}\n\n"
            f"💎 Current user: {row[3]:g} USDT\n"
            f"👑 Current reseller: {row[4]:g} USDT\n\n"
            "✍️ Send TWO prices on separate lines:\n\n0.24\n0.11\n\n"
            "1️⃣ First = User USDT price\n2️⃣ Second = Reseller USDT price",
            reply_markup=cancel_button_keyboard())
        return

    if data == "admin_usdt_rate":
        context.user_data['state'] = 'WAIT_USDT_RATE'
        await query.edit_message_text(f"💱 Current rate: 1 USDT = ₹{usdt_rate():.2f}\n\nSend new INR rate (example: 90):", reply_markup=cancel_button_keyboard())
        return
    if data == "admin_usdt_plans":
        rows = cursor.execute("SELECT p.id, x.name, p.duration, p.usdt_price FROM plans p JOIN products x ON x.pid=p.product_pid ORDER BY x.name,p.id").fetchall()
        kb = [[button(f"{name} / {duration} — {price:g} USDT", f"admin_usdt_plan_{pid}")] for pid,name,duration,price in rows]
        kb.append([back_button('admin_menu_settings')])
        await query.edit_message_text("💎 Select plan to set normal + reseller USDT prices:", reply_markup=InlineKeyboardMarkup(kb))
        return
    if data.startswith('admin_usdt_plan_'):
        context.user_data['usdt_edit_plan'] = int(data.rsplit('_',1)[1])
        context.user_data['state'] = 'WAIT_PLAN_USDT_PRICE'
        await query.edit_message_text("Send NORMAL USDT price (e.g. 0.5):", reply_markup=cancel_button_keyboard())
        return
    if IS_CHILD_BOT and data.startswith('admin_import_'):
        if not is_main_admin(user_id):
            return
        back_rows = [[back_button('admin_menu_product')]]
        try:
            if data == 'admin_import_main':
                prods = await asyncio.to_thread(main_catalog_list)
                prods = [p for p in prods if len('admin_import_prod_' + str(p[0])) <= 60]
                if not prods:
                    await query.edit_message_text('📭 The Main Bot has no products to import yet.', reply_markup=InlineKeyboardMarkup(back_rows))
                    return
                rows = [[button('📥 Import ALL Products', 'admin_import_all', style='success')]]
                rows += [[button(f'📦 {str(name)[:38]} ({n})', f'admin_import_prod_{pid}')] for pid, name, n in prods[:60]]
                rows.append([back_button('admin_menu_product')])
                await query.edit_message_text(
                    '📥 IMPORT FROM MAIN BOT\n━━━━━━━━━━━━━━━━━━━━\n\n'
                    'Pick a product to copy its plans here. Your customers pay YOUR prices '
                    '(you can change them in Pricing Management). When you have no key of your own, '
                    'the key is taken from the Main Bot and the wholesale price is deducted from your '
                    'Main Bot wallet.',
                    reply_markup=InlineKeyboardMarkup(rows))
                return
            pids = None if data == 'admin_import_all' else [data[len('admin_import_prod_'):]]
            n_prod, n_plan = await asyncio.to_thread(import_main_products, pids)
            await query.edit_message_text(
                f'✅ Imported {n_prod} product(s) and {n_plan} new plan(s).\n\n'
                'Selling prices start equal to the Main Bot prices. Change them from Pricing Management.',
                reply_markup=InlineKeyboardMarkup(back_rows))
        except Exception:
            logging.exception('Import from main bot failed')
            await query.edit_message_text('❌ Could not read the Main Bot database. Make sure the Main Bot is running.',
                                          reply_markup=InlineKeyboardMarkup(back_rows))
        return
    if data == 'admin_child_manager':
        if IS_CHILD_BOT or user_id != ADMIN_ID:
            await query.answer('Owner only', show_alert=True)
            return
        await query.edit_message_text(manager_home_text(), parse_mode='HTML', reply_markup=manager_keyboard())
        return
    if data == "admin_main_panel":
        context.user_data.pop('admin_menu', None)
        context.user_data['state'] = None
        await refresh_admin_panel(context, query)

    elif data.startswith("admin_menu_"):
        key = data.split("admin_menu_", 1)[1]
        if key == "adminmgmt" and not is_main_admin(user_id):
            await query.answer("Owner only", show_alert=True)
            return
        if key in ADMIN_MENU_KEYS:
            context.user_data['admin_menu'] = key
            context.user_data['state'] = None
            await refresh_admin_panel(context, query)
        else:
            await query.answer("Unknown admin section", show_alert=True)

    elif data == "admin_back_panel":
        context.user_data['state'] = None
        context.user_data.pop('admin_menu', None)
        await refresh_admin_panel(context, query)

    # ===== PRODUCT OFFER (NEW) =====
    elif data == "admin_prod_offer":
        context.user_data['state'] = None
        for k in ('prodoffer_pid', 'prodoffer_target', 'prodoffer_pct', 'api_variant_pid', 'pv_plan_id'):
            context.user_data.pop(k, None)
        cursor.execute("SELECT pid, name FROM products ORDER BY sort_order, name")
        prods = cursor.fetchall()
        if not prods:
            await query.edit_message_text("No products found.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = []
        for p in prods:
            pct, target = get_product_offer(p[0])
            if pct > 0:
                short = {"reseller": "Reseller", "users": "Users", "custom": "Custom", "all": "All"}[target]
                label = f"🎯 {p[1]} ({fmt_pct(pct)}% • {short})"
            else:
                label = f"➕ {p[1]} (No Offer)"
            keyboard.append([button(label, f"prodoffer_prod_{p[0]}")])
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text(
            "🎯 **PRODUCT OFFER** 🎯\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            "Select a product to set a discount on **that product only**.\n"
            "You can give it to Reseller / Users / Custom Users / All Users.",
            parse_mode="Markdown",
            reply_markup=InlineKeyboardMarkup(keyboard)
        )

    elif data.startswith("prodoffer_prod_"):
        pid = data.split("prodoffer_prod_", 1)[1]
        cursor.execute("SELECT 1 FROM products WHERE pid = ?", (pid,))
        if not cursor.fetchone():
            await query.answer("❌ Product not found!", show_alert=True)
            return
        context.user_data['state'] = None
        context.user_data['prodoffer_pid'] = pid
        text, keyboard = build_product_offer_screen(pid)
        await query.edit_message_text(text, parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("prodoffer_tgt_"):
        target = data.split("prodoffer_tgt_", 1)[1]
        pid = context.user_data.get('prodoffer_pid')
        if not pid or target not in OFFER_TARGET_LABELS:
            await query.answer("❌ Session expired, please select the product again.", show_alert=True)
            await refresh_admin_panel(context, query)
            return
        context.user_data['prodoffer_target'] = target
        context.user_data['state'] = 'WAIT_PRODUCT_OFFER_PERCENT'
        cursor.execute("SELECT name FROM products WHERE pid = ?", (pid,))
        prow = cursor.fetchone()
        pname = escape_markdown(prow[0]) if prow else escape_markdown(pid)
        await query.edit_message_text(
            f"🎯 **PRODUCT OFFER — {pname}**\n"
            f"━━━━━━━━━━━━━━━━━━━━\n\n"
            f"👥 **Target:** {OFFER_TARGET_LABELS[target]}\n\n"
            f"➡️ Send the discount percentage (1-100):\n"
            f"*(Example: `5` or `10`)*",
            parse_mode="Markdown",
            reply_markup=cancel_button_keyboard()
        )

    elif data == "prodoffer_remove":
        pid = context.user_data.get('prodoffer_pid')
        if not pid:
            await query.answer("❌ Session expired, please select the product again.", show_alert=True)
            await refresh_admin_panel(context, query)
            return
        clear_product_offer(pid)
        await query.answer("✅ Offer removed!", show_alert=True)
        text, keyboard = build_product_offer_screen(pid)
        await safe_edit_message_text(query, text, parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    # ===== BAN MANAGEMENT callbacks =====
    elif data == "admin_ban_user":
        context.user_data['state'] = 'WAIT_BAN_USER_ID'
        await query.edit_message_text(
            "🔨 **BAN USER** 🔨\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            "➡️ Send the User ID to ban:\n"
            "*(Example: `123456789`)*\n\n"
            "💡 You can also add a reason after the ID:\n"
            "*(Example: `123456789 spamming`)*",
            parse_mode="Markdown",
            reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_unban_user":
        context.user_data['state'] = None
        banned = get_all_banned_users()
        rows = [[button(f"{(name or 'Unknown')[:24]} | @{(uname or 'none')[:20]} | {uid}", f"unban_pick_{uid}")] for uid, name, uname, _ in banned[:70]]
        rows.append([back_button('admin_menu_banmgmt')])
        await query.edit_message_text(f"UNBAN USER\n\nSelect a banned user ({len(banned)} total):", reply_markup=InlineKeyboardMarkup(rows))

    elif data.startswith('unban_pick_'):
        uid = int(data.removeprefix('unban_pick_'))
        if unban_user(uid):
            delivered = await notify_user_unbanned(context, uid)
            message = f"✅ User {uid} unbanned successfully." + (" Notification sent." if delivered else " Notification could not be delivered (user may have blocked the bot).")
        else:
            message = 'User is not currently banned or does not exist.'
        banned = get_all_banned_users()
        rows = [[button(f"{(name or 'Unknown')[:24]} | @{(uname or 'none')[:20]} | {user_id}", f"unban_pick_{user_id}")] for user_id, name, uname, _ in banned[:70]]
        rows.append([back_button('admin_menu_banmgmt')])
        await query.edit_message_text(message + f"\n\nRemaining banned users: {len(banned)}", reply_markup=InlineKeyboardMarkup(rows))

    elif data == "admin_check_ban_list":
        banned = get_all_banned_users()
        text = "🚫 **BANNED USERS LIST** 🚫\n━━━━━━━━━━━━━━━━━━━━\n\n"
        if not banned:
            text += "✅ No banned users\\."
        else:
            text += f"📊 Total Banned: {len(banned)}\n\n"
            for i, (uid, fname, uname, reason) in enumerate(banned[:30], 1):
                name_disp = md_escape(fname) if fname else "N/A"
                uname_disp = f"@{md_escape(uname)}" if uname else "N/A"
                reason_disp = md_escape(reason) if reason else "No reason"
                text += (
                    f"#{i}\n"
                    f"🆔 *User ID:* `{uid}`\n"
                    f"👤 *Name:* {name_disp}\n"
                    f"🏷️ *Username:* {uname_disp}\n"
                    f"📝 *Reason:* {reason_disp}\n"
                    f"─────────────────────\n"
                )
            if len(banned) > 30:
                text += f"\n_…and {len(banned) - 30} more\\. Use Export Ban List for the full list\\._"
        text += "\n━━━━━━━━━━━━━━━━━━━━"
        await safe_edit_message_text(query, text[:4000], parse_mode="MarkdownV2", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))

    elif data == "admin_export_ban_list":
        try:
            txt = build_ban_list_txt()
            banned = get_all_banned_users()
            await send_txt_file(
                context.bot, ADMIN_ID, txt, "ban_list.txt",
                caption=f"🚫 Ban List ({len(banned)} users)"
            )
            await query.edit_message_text(
                f"✅ **Ban List** file sent above 👆\n\nTotal banned: {len(banned)}",
                parse_mode="Markdown",
                reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]])
            )
        except Exception as e:
            logging.error(f"Failed to send ban list txt: {e}")
            await query.edit_message_text(
                f"❌ Failed to create the file: {e}",
                reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]])
            )

    # ===== Admin Management callbacks =====
    elif data == "admin_add_admin":
        context.user_data['state'] = 'WAIT_ADD_ADMIN_ID'
        await query.edit_message_text(
            "➕ **ADD ADMIN** ➕\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            "New admins get **full admin access except Admin Management**.\n"
            "They cannot add or remove admins.\n\n"
            "➡️ Send the User ID to promote:\n"
            "*(Example: `123456789`)*",
            parse_mode="Markdown",
            reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_rem_admin":
        admins = get_all_broadcast_admins()
        if not admins:
            await query.edit_message_text(
                "🛡️ **REMOVE ADMIN**\n\n⚠️ No broadcast admins added yet.",
                parse_mode="Markdown",
                reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]])
            )
            return
        keyboard = []
        for a in admins:
            uid, fname, uname = a
            label = escape_markdown(fname) if fname else str(uid)
            keyboard.append([button(f"❌ {label} ({uid})", f"deladmin_{uid}")])
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text(
            "🛡️ **REMOVE ADMIN**\n\nSelect a broadcast admin to remove:",
            parse_mode="Markdown",
            reply_markup=InlineKeyboardMarkup(keyboard)
        )

    elif data.startswith("deladmin_"):
        try:
            uid = int(data.split("_", 1)[1])
        except ValueError:
            await query.answer("❌ Invalid ID.", show_alert=True)
            return
        if uid == ADMIN_ID:
            await query.answer("❌ The owner cannot be removed.", show_alert=True)
            return
        removed = remove_broadcast_admin(uid)
        if removed:
            await query.answer("✅ Admin removed!", show_alert=True)
            try:
                await context.bot.send_message(
                    chat_id=uid,
                    text="⚠️ *Your admin access has been removed.*",
                    parse_mode="Markdown"
                )
            except Exception:
                pass
        else:
            await query.answer("❌ Admin not found.", show_alert=True)
        await refresh_admin_panel(context, query)

    elif data == "admin_check_admins":
        owner = get_user(ADMIN_ID)
        owner_name = escape_markdown(owner[2]) if owner and owner[2] else "Owner"
        owner_uname = f"@{escape_markdown(owner[1])}" if owner and owner[1] else "N/A"

        admins = get_all_broadcast_admins()

        text = (
            f"🛡️ **ADMIN LIST** 🛡️\n"
            f"━━━━━━━━━━━━━━━━━━━━\n\n"
            f"👑 **Main Admin (Full Access)**\n"
            f"👤 **Name:** {owner_name}\n"
            f"🏷️ **Username:** {owner_uname}\n"
            f"🆔 **User ID:** `{ADMIN_ID}`\n"
            f"------------------------------------\n"
        )

        if not admins:
            text += "\n📢 No broadcast admins added yet."
        else:
            text += f"\n📢 **Broadcast Admins ({len(admins)})**\n\n"
            for i, a in enumerate(admins, 1):
                uid, fname, uname = a
                fname_disp = escape_markdown(fname) if fname else "N/A"
                uname_disp = f"@{escape_markdown(uname)}" if uname else "N/A"
                text += (
                    f"#{i}\n"
                    f"👤 **Name:** {fname_disp}\n"
                    f"🏷️ **Username:** {uname_disp}\n"
                    f"🆔 **User ID:** `{uid}`\n"
                    f"------------------------------------\n"
                )

        keyboard = [[back_button("admin_back_panel")]]
        await query.edit_message_text(text[:4000], parse_mode="Markdown",
                                      reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "admin_toggle_maintenance":
        new_state = not is_bot_maintenance()
        set_bot_maintenance(new_state)
        await query.answer("🛠 Bot Maintenance ENABLED" if new_state else "✅ Bot Maintenance DISABLED — the bot is live for everyone again!", show_alert=True)
        await refresh_admin_panel(context, query)

    elif data == "admin_toggle_reseller_menu":
        new_state = not is_reseller_enabled()
        set_reseller_enabled(new_state)
        await query.answer(f"🌟 Reseller Menu {'ENABLED' if new_state else 'DISABLED'}!", show_alert=True)
        await refresh_admin_panel(context, query)

    elif data == "admin_toggle_free_reseller":
        enabled = not is_free_reseller()
        set_setting('free_reseller', '1' if enabled else '0')
        await query.answer('Free Reseller ON — users unlock for free on click.' if enabled else 'Free Reseller OFF — deposit threshold required.', show_alert=True)
        await refresh_admin_panel(context, query)

    elif data == "admin_toggle_all_reseller":
        new_state = not is_all_reseller_price()
        set_all_reseller_price(new_state)
        await query.answer(
            "🌍 All User Reseller ENABLED — every user now pays reseller price!" if new_state
            else "🌍 All User Reseller DISABLED — normal users pay normal price again.",
            show_alert=True
        )
        await refresh_admin_panel(context, query)

    elif data == "admin_set_global_offer":
        curr = get_global_offer_percent()
        context.user_data['state'] = 'WAIT_GLOBAL_OFFER_PERCENT'
        await query.edit_message_text(
            f"🎁 **GET ALL USERS OFFER** 🎁\n\n"
            f"Current Offer: {curr}% OFF for ALL users\n\n"
            f"➡️ Send the discount percentage to apply for EVERY user, on EVERY product "
            f"(on top of their normal/reseller price):\n*(Example: `15` for 15% OFF)*\n\n"
            f"Send `0` to disable the offer and restore normal pricing.",
            parse_mode="Markdown",
            reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_shop_layout":
        await query.answer()
        await query.edit_message_text("🛍 Select shop product layout:", reply_markup=InlineKeyboardMarkup([
            [button("Zig Zag (2 per row)", "admin_layout_zigzag")],
            [button("Line By Line (1 per row)", "admin_layout_line")],
            [back_button("admin_menu_settings")]]))

    elif data in ("admin_layout_zigzag", "admin_layout_line"):
        set_setting("shop_product_layout", "line" if data.endswith("line") else "zigzag")
        await query.answer("Shop layout updated")
        await query.edit_message_text("✅ Shop product layout updated. Open Shop Now to see the change.", reply_markup=InlineKeyboardMarkup([[back_button("admin_menu_settings")]]))

    elif data == "admin_view_all_prices":
        try:
            txt = build_all_prices_txt()
            await send_txt_file(
                context.bot, ADMIN_ID, txt, "all_prices.txt",
                caption="📋 All Product Prices (Product / Plan / Normal / Reseller / Variant)"
            )
            await query.edit_message_text(
                "✅ **All Prices** file sent above 👆",
                parse_mode="Markdown",
                reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]])
            )
        except Exception as e:
            logging.error(f"Failed to send all prices txt: {e}")
            await query.edit_message_text(
                f"❌ Failed to create the file: {e}",
                reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]])
            )

    elif data == "admin_get_all_num":
        try:
            txt = build_all_numbers_txt()
            cursor.execute("SELECT COUNT(*) FROM users WHERE is_verified = 1")
            cnt = cursor.fetchone()[0] or 0
            await send_txt_file(
                context.bot, ADMIN_ID, txt, "all_verified_users.txt",
                caption=f"📱 All Verified Users ({cnt}) — Username / Name / Number / User ID"
            )
            await query.edit_message_text(
                f"✅ **Get All Num** file sent above 👆\n\nTotal verified users: {cnt}",
                parse_mode="Markdown",
                reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]])
            )
        except Exception as e:
            logging.error(f"Failed to send all numbers txt: {e}")
            await query.edit_message_text(
                f"❌ Failed to create the file: {e}",
                reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]])
            )

    elif data == "admin_bot_stats":
        cursor.execute("SELECT COUNT(*) FROM users")
        total_users = cursor.fetchone()[0] or 0
        cursor.execute("SELECT COUNT(*) FROM users WHERE has_purchased = 1")
        active_buyers = cursor.fetchone()[0] or 0
        cursor.execute("SELECT COUNT(*), COALESCE(SUM(price), 0) FROM history")
        total_sales_count, total_sales_amt = cursor.fetchone()
        total_sales_count = total_sales_count or 0
        total_sales_amt = total_sales_amt or 0.0
        # Revenue is derived from actual delivered order history (INR), not catalog prices.
        cursor.execute("SELECT COUNT(DISTINCT order_id) FROM history WHERE order_id IS NOT NULL AND TRIM(order_id) <> ''")
        tracked_order_count = cursor.fetchone()[0] or 0
        cursor.execute("SELECT COUNT(*), COALESCE(SUM(amount), 0) FROM payments WHERE UPPER(status) = 'SUCCESS'")
        total_deposit_count, total_deposit_amount = cursor.fetchone()
        total_deposit_count = total_deposit_count or 0
        total_deposit_amount = total_deposit_amount or 0.0
        cursor.execute("SELECT COUNT(*) FROM users WHERE is_reseller = 1")
        total_resellers = cursor.fetchone()[0] or 0
        cursor.execute("""
            SELECT COUNT(*), COALESCE(SUM(price), 0) FROM history
            WHERE date(datetime(date, '+5 hours', '+30 minutes')) = date(datetime('now', '+5 hours', '+30 minutes'))
        """)
        today_sales_count, today_sales_amt = cursor.fetchone()
        today_sales_count = today_sales_count or 0
        today_sales_amt = today_sales_amt or 0.0
        cursor.execute("""
            SELECT COUNT(*), COALESCE(SUM(price), 0) FROM history
            WHERE strftime('%Y-%m', datetime(date, '+5 hours', '+30 minutes'))
                = strftime('%Y-%m', datetime('now', '+5 hours', '+30 minutes'))
        """)
        month_sales_count, month_sales_amt = cursor.fetchone()
        month_sales_count = month_sales_count or 0
        month_sales_amt = month_sales_amt or 0.0
        cursor.execute("""
            SELECT COUNT(*), COALESCE(SUM(price), 0) FROM history
            WHERE date(datetime(date, '+5 hours', '+30 minutes')) >= date(datetime('now', '+5 hours', '+30 minutes'), '-6 days')
              AND date(datetime(date, '+5 hours', '+30 minutes')) <= date(datetime('now', '+5 hours', '+30 minutes'))
        """)
        last7_sales_count, last7_sales_amt = cursor.fetchone()
        last7_sales_count = last7_sales_count or 0
        last7_sales_amt = last7_sales_amt or 0.0

        cursor.execute("""
            SELECT COUNT(*), COALESCE(SUM(price), 0) FROM history
            WHERE strftime('%Y-%m', datetime(date, '+5 hours', '+30 minutes'))
                = strftime('%Y-%m', date(datetime('now', '+5 hours', '+30 minutes'), 'start of month', '-1 month'))
        """)
        previous_month_sales_count, previous_month_sales_amt = cursor.fetchone()
        previous_month_sales_count = previous_month_sales_count or 0
        previous_month_sales_amt = previous_month_sales_amt or 0.0

        cursor.execute("SELECT COUNT(*) FROM products")
        total_products = cursor.fetchone()[0] or 0

        cursor.execute("""
            SELECT COUNT(*), COALESCE(SUM(amount), 0) FROM payments
            WHERE status = 'SUCCESS'
              AND date(datetime(date, '+5 hours', '+30 minutes')) = date(datetime('now', '+5 hours', '+30 minutes'))
        """)
        today_pay_count, today_pay_amt = cursor.fetchone()
        today_pay_count = today_pay_count or 0
        today_pay_amt = today_pay_amt or 0.0

        cursor.execute("SELECT COUNT(*) FROM users WHERE is_banned = 1")
        banned_count = cursor.fetchone()[0] or 0

        # Rankings are based on successfully recorded purchase history,
        # not product catalog entries or payment deposits.
        cursor.execute("""
            SELECT TRIM(item_name), COUNT(*) AS sold,
                   COALESCE(SUM(price), 0) AS revenue
            FROM history
            WHERE item_name IS NOT NULL AND TRIM(item_name) <> ''
            GROUP BY TRIM(item_name)
            ORDER BY sold DESC, revenue DESC, TRIM(item_name) ASC
            LIMIT 5
        """)
        best_sellers = cursor.fetchall()
        cursor.execute("SELECT COUNT(DISTINCT user_id) FROM history")
        unique_buyers = cursor.fetchone()[0] or 0
        cursor.execute("SELECT COUNT(*) FROM payments WHERE status IN ('PENDING', 'pending')")
        pending_payments = cursor.fetchone()[0] or 0
        avg_order = total_sales_amt / total_sales_count if total_sales_count else 0.0
        best_sellers_text = "\n".join(
            f"{index}. {escape_markdown(name)} — {sold} orders | ₹{revenue:.2f}"
            for index, (name, sold, revenue) in enumerate(best_sellers, 1)
        ) if best_sellers else "No completed orders recorded yet."

        text = (
            f"📊 **BOT STATS (LIVE)** 📊\n"
            f"━━━━━━━━━━━━━━━━━━━━\n\n"
            f"👥 **Total Registered Users:** {total_users}\n\n"
            f"🛒 **Active Buyers:** {active_buyers}\n\n"
            f"💰 **Total Sales:** {total_sales_count} orders | ₹{total_sales_amt:,.2f}\n\n"
            f"📦 **Total Delivered Keys:** {total_sales_count}\n\n"
            f"🧾 **Tracked Orders:** {tracked_order_count}\n\n"
            f"🌟 **Total Resellers:** {total_resellers}\n\n"
            f"🚫 **Banned Users:** {banned_count}\n\n"
            f"📅 **Today's Sales:** {today_sales_count} orders | ₹{today_sales_amt:,.2f}\n\n"
            f"📆 **Last 7 Days:** {last7_sales_count} orders | ₹{last7_sales_amt:,.2f}\n\n"
            f"🗓️ **This Month (calendar month):** {month_sales_count} orders | ₹{month_sales_amt:,.2f}\n\n"
            f"📅 **Previous Full Month:** {previous_month_sales_count} orders | ₹{previous_month_sales_amt:,.2f}\n\n"
            f"📦 **Total Active Products:** {total_products}\n\n"
            f"💳 **Today's Payment Received:** {today_pay_count} txns | ₹{today_pay_amt:,.2f}\n\n"
            f"💳 **Total Successful Deposits:** {total_deposit_count} txns | ₹{total_deposit_amount:,.2f}\n\n"
            f"👤 **Unique Buyers:** {unique_buyers}\n\n"
            f"📈 **Average Order Value:** ₹{avg_order:,.2f}\n\n"
            f"⏳ **Pending Payments:** {pending_payments}\n\n"
            f"🏆 **TOP 5 BEST-SELLING PRODUCTS**\n\n"
            f"{best_sellers_text.replace(chr(10), chr(10) + chr(10))}\n\n"
            f"━━━━━━━━━━━━━━━━━━━━"
        )
        keyboard = [
            [button("🔄 Refresh", "admin_bot_stats")],
            [button("🧾 Check All Payments", "admin_check_payments")],
            [back_button("admin_back_panel")]
        ]
        await safe_edit_message_text(query, text, parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "admin_check_payments":
        cursor.execute("""
            SELECT payments.amount, payments.provider, payments.date, payments.user_id,
                   payments.order_id, users.full_name, users.username
            FROM payments LEFT JOIN users ON payments.user_id = users.user_id
            WHERE payments.status = 'SUCCESS'
              AND date(datetime(payments.date, '+5 hours', '+30 minutes'))
                  = date(datetime('now', '+5 hours', '+30 minutes'))
            ORDER BY (payments.date IS NULL), payments.date DESC
        """)
        rows = cursor.fetchall()

        text = "🧾 **TODAY'S PAYMENTS** 🧾\n━━━━━━━━━━━━━━━━━━━━\n\n"
        if not rows:
            text += "⚠️ No payments received today yet."
        else:
            total = 0.0
            truncated = False
            for r in rows:
                amt, provider, pay_date, uid, order_id, fname, uname = r
                amt = amt or 0.0
                total += amt
                prov_disp = (provider or "fampay").upper()
                name_disp = escape_markdown(fname) if fname else "N/A"
                uname_disp = f"@{escape_markdown(uname)}" if uname else "N/A"
                when = to_ist_str(pay_date)
                entry = (
                    f"💵 **Amount:** ₹{amt:.2f}\n"
                    f"💠 **Type:** {prov_disp}\n"
                    f"👤 **Name:** {name_disp}\n"
                    f"🏷️ **Username:** {uname_disp}\n"
                    f"🆔 **User ID:** `{uid}`\n"
                    f"🕒 **Time:** {when} (IST)\n"
                    f"------------------------------------\n"
                )
                if len(text) + len(entry) > 3600:
                    truncated = True
                    break
                text += entry
            text += f"\n💰 **Total Received Today:** ₹{total:.2f}"
            if truncated:
                text += "\n*(List truncated due to message length limit — use Refresh after clearing older ones if needed)*"

        keyboard = [
            [button("🔄 Refresh", "admin_check_payments")],
            [button("📊 Back To Bot Stats", "admin_bot_stats")],
            [back_button("admin_back_panel")]
        ]
        await safe_edit_message_text(query, text[:4090], parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "admin_set_support_uname":
        curr = get_support_username()
        context.user_data['state'] = 'WAIT_SUPPORT_UNAME'
        await query.edit_message_text(
            f"☎️ **SET SUPPORT USERNAME**\n\n"
            f"Current Username: `@{curr}`\n\n"
            f"➡️ Send the new Telegram username (without @):\n*(Example: `ROHIT_EXE07`)*",
            parse_mode="Markdown",
            reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_add_prod":
        context.user_data['state'] = 'WAIT_PROD_NAMES_BULK'
        text = (
            "➕ **ADD PRODUCT(S)** ➕\n\n"
            "➡️ **Step 1/2:** Send the product name(s), one per line:\n"
            "*(Example:*\n`Drip`\n`Hg`\n`Prime`*)*\n\n"
            "One product will be created for each name you send."
        )
        await query.edit_message_text(text, parse_mode="Markdown", reply_markup=cancel_button_keyboard())

    elif data == "admin_rem_prod":
        cursor.execute("SELECT pid, name FROM products ORDER BY sort_order, name")
        prods = cursor.fetchall()
        if not prods:
            await query.edit_message_text("No products to remove.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = [[button(f"❌ {p[1]} ({p[0]})", f"del_prod_{p[0]}")] for p in prods]
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("Select product to remove:", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("del_prod_"):
        pid = data.split("_", 2)[2]
        product_row = cursor.execute("SELECT name FROM products WHERE pid = ?", (pid,)).fetchone()
        if not product_row:
            await query.answer("Product already removed.", show_alert=True)
            return
        product_name = str(product_row[0])
        with DB_LOCK:
            cursor.execute("CREATE TABLE IF NOT EXISTS deleted_catalog_products (pid TEXT PRIMARY KEY)")
            cursor.execute("INSERT OR IGNORE INTO deleted_catalog_products (pid) VALUES (?)", (pid,))
            cursor.execute("DELETE FROM products WHERE pid = ?", (pid,))
            cursor.execute("DELETE FROM plans WHERE product_pid = ?", (pid,))
            cursor.execute("DELETE FROM keys WHERE product_pid = ?", (pid,))
            cursor.execute("DELETE FROM product_offer_users WHERE pid = ?", (pid,))
            conn.commit()
        await query.answer("✅ Product removed successfully!", show_alert=True)
        await query.edit_message_text(
            f"✅ <b>PRODUCT REMOVED SUCCESSFULLY</b>\n━━━━━━━━━━━━━━━━━━━━\n📦 Product: {html.escape(product_name)}\n🆔 ID: {html.escape(pid)}\n\nThis product will no longer appear in Shop Now.",
            parse_mode="HTML", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]])
        )

    elif data == "admin_add_plan":
        cursor.execute("SELECT pid, name FROM products ORDER BY sort_order, name")
        prods = cursor.fetchall()
        if not prods:
            await query.edit_message_text("❌ Add a product first!", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = [[button(f"📦 {p[1]}", f"add_plan_prod_{p[0]}")] for p in prods]
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("Select Product for Plan:", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("add_plan_prod_"):
        pid = data.split("_", 3)[3]
        context.user_data['temp_pid'] = pid
        context.user_data['state'] = 'WAIT_PLAN_DURATIONS_BULK'
        await query.edit_message_text(
            "➡️ **Step 1/4:** Send the plan duration(s), one per line:\n"
            "*(Example:*\n`1 Hour`\n`2 Days`*)*\n\n"
            "One plan will be created for each duration you send.",
            parse_mode="Markdown",
            reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_rem_plan":
        cursor.execute("SELECT plans.id, products.name, plans.duration FROM plans JOIN products ON plans.product_pid = products.pid")
        plans = cursor.fetchall()
        plans = sorted(plans, key=lambda p: (p[1], parse_duration_hours(p[2])))
        if not plans:
            await query.edit_message_text("No active plans found.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = [[button(f"❌ {p[1]} - {p[2]}", f"del_plan_{p[0]}")] for p in plans]
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("Select Plan to remove:", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("del_plan_"):
        plan_id = data.split("_", 2)[2]
        cursor.execute("DELETE FROM plans WHERE id = ?", (plan_id,))
        conn.commit()
        await query.answer("✅ Plan removed!", show_alert=True)
        await refresh_admin_panel(context, query)

    elif data == "admin_edit_plan_info":
        cursor.execute("SELECT plans.id, products.name, plans.duration, plans.remote_duration FROM plans JOIN products ON plans.product_pid = products.pid")
        plans = cursor.fetchall()
        plans = sorted(plans, key=lambda p: (p[1], parse_duration_hours(p[2])))
        if not plans:
            await query.edit_message_text("No active plans found.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = [[button(f"✏️ {p[1]} - {p[2]}", f"editplaninfo_{p[0]}")] for p in plans]
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("✏️ **EDIT PLAN INFO** ✏️\n\nSelect a plan to view/change its Duration Name or Variant ID:", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("editplaninfo_"):
        plan_id = data.split("editplaninfo_", 1)[1]
        cursor.execute("SELECT products.name, plans.duration, COALESCE(plans.variant_id, '') FROM plans JOIN products ON plans.product_pid = products.pid WHERE plans.id = ?", (plan_id,))
        row = cursor.fetchone()
        if not row:
            await query.answer("❌ Plan not found!", show_alert=True)
            return
        text = (
            f"✏️ **EDIT PLAN — {escape_markdown(row[0])}**\n"
            f"━━━━━━━━━━━━━━━━━━━━\n\n"
            f"⏱️ **Current Duration Name:** `{row[1]}`\n"
            f"🆔 **Current Variant ID:** `{row[2] or 'Not set'}`\n"
            f"Select what you want to change:"
        )
        keyboard = [
            [button("✏️ Edit Duration Name", f"editplandur_{plan_id}")],
            [button("🔗 Set Variant ID (Catalog)", f"admin_pv_plan_{plan_id}")],
            [back_button("admin_edit_plan_info")]
        ]
        await query.edit_message_text(text, parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("editplandur_"):
        plan_id = data.split("editplandur_", 1)[1]
        context.user_data['editplan_id'] = plan_id
        context.user_data['state'] = 'WAIT_EDIT_PLAN_DURATION_NAME'
        await query.edit_message_text("➡️ Enter new Duration Name shown to users:\n*(Example: `7 Days`)*", parse_mode="Markdown", reply_markup=cancel_button_keyboard())

    elif data.startswith("editplanremote_"):
        plan_id = data.split("editplanremote_", 1)[1]
        context.user_data['editplan_id'] = plan_id
        context.user_data['state'] = 'WAIT_EDIT_PLAN_REMOTE_DUR'
        await query.edit_message_text("➡️ Enter new Remote API Duration code:\n*(Example: `7d`)*", parse_mode="Markdown", reply_markup=cancel_button_keyboard())

    elif data == "admin_set_prod_apks":
        cursor.execute("SELECT pid, name, apk_files, apk_links, apk_video FROM products ORDER BY sort_order, name")
        prods = cursor.fetchall()
        if not prods:
            await query.edit_message_text("No products found.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = []
        for p in prods:
            pid, pname = p[0], p[1]
            has_content = (len(p) > 2 and p[2]) or (len(p) > 3 and p[3]) or (len(p) > 4 and p[4])
            label = f"📥 {pname} (Manage existing)" if has_content else f"➕ {pname} (Not Set)"
            keyboard.append([button(label, f"apklinks_prod_{pid}")])
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text(
            "📥 **Select a product to set its APK file(s) / Link(s) / Video:**\n"
            "_(Step 1: APK file attachments — skippable. Step 2: optional download link(s) — skippable. "
            "Step 3: an actual video attachment — skippable.)_",
            parse_mode="Markdown",
            reply_markup=InlineKeyboardMarkup(keyboard)
        )

    elif data.startswith("apkmanage_prod_"):
        pid = data[len("apkmanage_prod_"):]
        context.user_data['state'] = None
        row = conn.execute("SELECT name, apk_files, apk_links, apk_video FROM products WHERE pid = ?", (pid,)).fetchone()
        if not row:
            await query.answer("Product not found.", show_alert=True)
            return
        files_count = len([x for x in (row[1] or "").split("\n") if x.strip()])
        links_count = len([x for x in (row[2] or "").split("\n") if x.strip()])
        keyboard = [
            [button("👁 View Current APKs & Links", f"apkview_prod_{pid}")],
            [button("✏️ Add / Update Files, Links & Video", f"apklinks_prod_{pid}")],
            [button(f"🗑 Remove APK Files ({files_count})", f"apkclear_files_{pid}")],
            [button(f"🗑 Remove Links ({links_count})", f"apkclear_links_{pid}")],
            [button("🗑 Remove Setup Video", f"apkclear_video_{pid}")],
            [button("🗑 Remove ALL Product Downloads", f"apkclear_all_{pid}")],
            [back_button("admin_set_prod_apks")]
        ]
        await query.edit_message_text(
            f"📥 **MANAGE PRODUCT DOWNLOADS**\n\nProduct: {row[0]}\nAPK files: {files_count}\nLinks: {links_count}\nSetup video: {'Set ✅' if row[3] else 'Not set'}\n\nChoose what to change or remove.",
            parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard)
        )

    elif data.startswith("apkview_prod_"):
        pid = data[len("apkview_prod_"):]
        row = conn.execute("SELECT name, apk_files, apk_links, apk_video FROM products WHERE pid=?", (pid,)).fetchone()
        if not row:
            await query.answer("Product not found", show_alert=True)
            return
        files = [x.split("|||", 1)[-1] for x in (row[1] or "").splitlines() if x.strip()]
        links = [x for x in (row[2] or "").splitlines() if x.strip()]
        preview = "📦 CURRENT PRODUCT DOWNLOADS\n\n" + str(row[0]) + "\n\n"
        preview += "APK files:\n" + ("\n".join("• " + x for x in files) if files else "Not set")
        preview += "\n\nLinks:\n" + ("\n".join(links) if links else "Not set")
        preview += "\n\nSetup video: " + ("Set" if row[3] else "Not set")
        await query.edit_message_text(preview[:3900], reply_markup=InlineKeyboardMarkup([
            [button("✏️ Edit Files / Links", f"apklinks_prod_{pid}")],
            [back_button(f"apkmanage_prod_{pid}")]
        ]), disable_web_page_preview=True)

    elif data.startswith("apkclear_"):
        parts = data.split("_", 2)
        action, pid = parts[1], parts[2]
        col = {"files": "apk_files", "links": "apk_links", "video": "apk_video"}.get(action)
        if action == "all":
            conn.execute("UPDATE products SET apk_files = '', apk_links = '', apk_video = '' WHERE pid = ?", (pid,))
            conn.commit()
            await query.answer("All product downloads removed.")
        elif col:
            conn.execute(f"UPDATE products SET {col} = '' WHERE pid = ?", (pid,))
            conn.commit()
            await query.answer("Removed successfully.")
        else:
            await query.answer("Unknown action.", show_alert=True)
            return
        row = conn.execute("SELECT name, apk_files, apk_links, apk_video FROM products WHERE pid = ?", (pid,)).fetchone()
        if not row:
            await refresh_admin_panel(context, query)
            return
        files_count = len([x for x in (row[1] or "").split("\n") if x.strip()])
        links_count = len([x for x in (row[2] or "").split("\n") if x.strip()])
        keyboard = [
            [button("👁 View Current APKs & Links", f"apkview_prod_{pid}")],
            [button("✏️ Add / Update Files, Links & Video", f"apklinks_prod_{pid}")],
            [button(f"🗑 Remove APK Files ({files_count})", f"apkclear_files_{pid}")],
            [button(f"🗑 Remove Links ({links_count})", f"apkclear_links_{pid}")],
            [button("🗑 Remove Setup Video", f"apkclear_video_{pid}")],
            [button("🗑 Remove ALL Product Downloads", f"apkclear_all_{pid}")],
            [back_button("admin_set_prod_apks")]
        ]
        await query.edit_message_text(
            f"📥 **MANAGE PRODUCT DOWNLOADS**\n\nProduct: {row[0]}\nAPK files: {files_count}\nLinks: {links_count}\nSetup video: {'Set ✅' if row[3] else 'Not set'}",
            parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard)
        )

    elif data.startswith("apklinks_prod_"):
        pid = data.split("apklinks_prod_", 1)[1]
        cursor.execute("SELECT name, apk_files, apk_links, apk_video FROM products WHERE pid = ?", (pid,))
        row = cursor.fetchone()
        if not row:
            await query.answer("❌ Product not found!", show_alert=True)
            return
        context.user_data['apklinks_pid'] = pid
        curr_files_raw = row[1] if len(row) > 1 and row[1] else ""
        context.user_data['temp_apk_files'] = []
        for saved_entry in curr_files_raw.split("\n"):
            saved_entry = saved_entry.strip()
            if saved_entry:
                saved_parts = saved_entry.split("|||", 1)
                context.user_data['temp_apk_files'].append((saved_parts[0], saved_parts[1] if len(saved_parts) > 1 else "file.apk"))
        context.user_data['temp_apk_links'] = [x.strip() for x in (row[2] or "").split("\n") if x.strip()]
        context.user_data['temp_apk_video'] = row[3] or ""
        context.user_data['state'] = 'WAIT_PROD_APK_FILES'
        curr_files_count = len([f for f in curr_files_raw.split("\n") if f.strip()])
        curr_links = row[2] if len(row) > 2 and row[2] else "Not Set"
        curr_video_set = bool(len(row) > 3 and row[3])
        text = (
            f"📥 **SET APK/LINKS — {escape_markdown(row[0])}**\n\n"
            f"Current APK file(s): {curr_files_count if curr_files_count else 'Not Set'}\n"
            f"Current Links:\n`{curr_links}`\n"
            f"Current Video: {'Set ✅' if curr_video_set else 'Not Set'}\n\n"
            f"➡️ **Step 1:** Send your APK file(s) now — as real Telegram file attachments, one at "
            f"a time or several in a row, as many as you want. (These are delivered to buyers as "
            f"the actual file, via Telegram itself — no re-upload happens, so any size works.)\n\n"
            f"Or tap ⏭️ Skip Files if you only want to use a direct link + video instead.\n\n"
            f"When done, tap ✅ Confirm below."
        )
        keyboard = [
            [button("✅ Confirm & Continue", "apklinks_confirm")],
            [button("⏭️ Skip Files", "apklinks_skip_files")],
            [button("❌ Cancel", "admin_cancel_flow")]
        ]
        if curr_files_count or (row[2] or "").strip() or curr_video_set:
            keyboard.insert(2, [button("🗂 View / Remove Existing", f"apkmanage_prod_{pid}")])
        await query.edit_message_text(text, parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "apklinks_skip_files":
        pid = context.user_data.get('apklinks_pid')
        if not pid:
            await query.answer("❌ Session expired.", show_alert=True)
            await refresh_admin_panel(context, query)
            return
        # Skip means keep any previously saved files unchanged.
        context.user_data['state'] = 'WAIT_PROD_APK_LINKS'
        keyboard = [
            [button("✅ Confirm & Continue", "apklinks_confirm")],
            [button("⏭️ Skip Links", "apklinks_skip_links")],
            [button("❌ Cancel", "admin_cancel_flow")]
        ]
        await query.edit_message_text(
            "⏭️ Files skipped.\n\n"
            "➡️ **Step 2:** Send Link(s) now (optional) — one per line, or several "
            "messages. Or tap ⏭️ Skip Links if you don't want to add any.\n"
            "When done (or skipped), tap ✅ Confirm & Continue.",
            parse_mode="Markdown",
            reply_markup=InlineKeyboardMarkup(keyboard)
        )

    elif data == "apklinks_confirm":
        pid = context.user_data.get('apklinks_pid')
        if not pid:
            await query.answer("❌ Session expired.", show_alert=True)
            await refresh_admin_panel(context, query)
            return
        current_state = context.user_data.get('state')

        if current_state == 'WAIT_PROD_APK_FILES':
            files = context.user_data.get('temp_apk_files', [])
            if not files:
                await query.answer("⚠️ Send at least one APK file, or tap ⏭️ Skip Files!", show_alert=True)
                return
            context.user_data['state'] = 'WAIT_PROD_APK_LINKS'
            names_preview = "\n".join(f"• {n}" for _, n in files[:10])
            more = f"\n...and {len(files) - 10} more" if len(files) > 10 else ""
            keyboard = [
                [button("✅ Confirm & Continue", "apklinks_confirm")],
                [button("⏭️ Skip Links", "apklinks_skip_links")],
                [button("❌ Cancel", "admin_cancel_flow")]
            ]
            await query.edit_message_text(
                f"✅ Received {len(files)} APK file\\(s\\):\n{md_escape(names_preview)}{md_escape(more)}\n\n"
                f"➡️ **Step 2:** Send Link\\(s\\) now \\(optional\\) — one per line, or several "
                f"messages\\. Or tap ⏭️ Skip Links if you don't want to add any\\.\n"
                f"When done \\(or skipped\\), tap ✅ Confirm & Continue\\.",
                parse_mode="MarkdownV2",
                reply_markup=InlineKeyboardMarkup(keyboard)
            )
            return

        if current_state == 'WAIT_PROD_APK_LINKS':
            links = context.user_data.get('temp_apk_links', [])
            context.user_data['state'] = 'WAIT_PROD_APK_VIDEO'
            preview = "\n".join(links[:10]) if links else "(none)"
            more = f"\n...and {len(links) - 10} more" if len(links) > 10 else ""
            keyboard = [
                [button("⏭️ Skip Video", "apklinks_skip_video")],
                [button("❌ Cancel", "admin_cancel_flow")]
            ]
            await query.edit_message_text(
                f"✅ Link\\(s\\) saved: {len(links)}\n`{md_escape(preview)}`{md_escape(more)}\n\n"
                f"➡️ **Step 3:** Send the actual **video file** \\(as a real Telegram video attachment\\) "
                f"for this product — sent separately, in its own message, when a user buys\\. "
                f"Or tap ⏭️ Skip Video\\.",
                parse_mode="MarkdownV2",
                reply_markup=InlineKeyboardMarkup(keyboard)
            )
            return

        await query.answer("❌ Unexpected step, please start again.", show_alert=True)
        await refresh_admin_panel(context, query)

    elif data == "apklinks_skip_links":
        pid = context.user_data.get('apklinks_pid')
        if not pid:
            await query.answer("❌ Session expired.", show_alert=True)
            await refresh_admin_panel(context, query)
            return
        # Skip means keep previously saved links unchanged.
        context.user_data['state'] = 'WAIT_PROD_APK_VIDEO'
        keyboard = [
            [button("⏭️ Skip Video", "apklinks_skip_video")],
            [button("❌ Cancel", "admin_cancel_flow")]
        ]
        await query.edit_message_text(
            f"⏭️ Links skipped\\.\n\n"
            f"➡️ **Step 3:** Send the actual **video file** \\(as a real Telegram video attachment\\) "
            f"for this product — sent separately, in its own message, when a user buys\\. "
            f"Or tap ⏭️ Skip Video\\.",
            parse_mode="MarkdownV2",
            reply_markup=InlineKeyboardMarkup(keyboard)
        )

    elif data == "apklinks_skip_video":
        pid = context.user_data.get('apklinks_pid')
        if not pid:
            await query.answer("❌ Session expired.", show_alert=True)
            await refresh_admin_panel(context, query)
            return
        files = context.user_data.get('temp_apk_files', [])
        links = context.user_data.get('temp_apk_links', [])
        apk_files_str = "\n".join(f"{fid}|||{fname}" for fid, fname in files)
        apk_links_str = "\n".join(links)
        cursor.execute(
            "UPDATE products SET apk_files = ?, apk_links = ?, apk_video = ? WHERE pid = ?",
            (apk_files_str, apk_links_str, context.user_data.get('temp_apk_video', ""), pid)
        )
        conn.commit()
        context.user_data.pop('apklinks_pid', None)
        context.user_data.pop('temp_apk_files', None)
        context.user_data.pop('temp_apk_links', None)
        context.user_data.pop('temp_apk_video', None)
        context.user_data['state'] = None
        link_note = f" + {len(links)} Link(s)" if links else ""
        await query.answer("✅ Saved!", show_alert=False)
        await refresh_admin_panel(context, query, f"✅ {len(files)} APK file(s){link_note} saved! (No video)")

    elif data == "admin_add_keys":
        cursor.execute("SELECT pid, name FROM products ORDER BY sort_order, name")
        prods = cursor.fetchall()
        keyboard = [[button(f"📦 {p[1]}", f"key_prod_{p[0]}")] for p in prods]
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("Select Product to add keys:", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("key_prod_"):
        pid = data.split("_", 2)[2]
        cursor.execute("SELECT duration FROM plans WHERE product_pid = ?", (pid,))
        plans = cursor.fetchall()
        plans = sorted(plans, key=lambda p: parse_duration_hours(p[0]))
        keyboard = [[button(f"⏱️ {pl[0]}", f"key_plan_{pid}_{pl[0]}")] for pl in plans]
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("Select Duration for keys:", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("key_plan_"):
        rest = data.split("key_plan_", 1)[1]
        pid, _, dur = rest.rpartition("_")
        context.user_data['key_pid'] = pid
        context.user_data['key_dur'] = dur
        context.user_data['state'] = 'WAIT_KEYS_INPUT'
        await query.edit_message_text("➡️ Send keys line by line:", parse_mode="Markdown", reply_markup=cancel_button_keyboard())

    elif data == "admin_export_keys_txt":
        await query.answer()
        try:
            await send_txt_file(context.bot, user_id, build_keys_stock_txt(), "all_keys_stock.txt", caption="🔑 All Products / Plans / Keys — ACTIVE & SOLD")
        except Exception:
            logging.exception("Stock export failed")
            await context.bot.send_message(user_id, "❌ Stock export failed. Please retry.")

    elif data == "admin_check_keys" or data.startswith("admin_stock_page_"):
        await query.answer()
        page = int(data.rsplit("_", 1)[-1]) if data.startswith("admin_stock_page_") else 0
        conn = get_db_conn()
        stock = conn.execute("""SELECT p.name, pl.duration, k.key_value
            FROM keys k JOIN products p ON p.pid=k.product_pid
            JOIN plans pl ON pl.product_pid=k.product_pid AND pl.duration=k.duration
            ORDER BY p.name, pl.duration, k.id""").fetchall()
        groups = {}
        for name, duration, key in stock:
            groups.setdefault((name, duration), []).append(key)
        entries = list(groups.items())
        # Telegram message limit: page through inventory; code entities are tap-to-copy.
        pages, chunk, length = [], [], 0
        for (name, duration), keys in entries:
            heading = f"📦 <b>Product - {html.escape(str(name))}</b>\n⏱ <b>Plan - {html.escape(str(duration))}</b>\n"
            if len(heading) + length > 2900 and chunk:
                pages.append(''.join(chunk)); chunk=[]; length=0
            chunk.append(heading); length += len(heading)
            for key in keys:
                safe = html.escape(str(key))
                line = f"🔑 <code>{safe}</code> | ACTIVE\n"
                if length + len(line) > 2900:
                    pages.append(''.join(chunk)); chunk=[heading]; length=len(heading)
                chunk.append(line); length += len(line)
            chunk.append('\n'); length += 1
        if chunk: pages.append(''.join(chunk))
        if not pages: pages = ['No active manual keys found.']
        page = max(0, min(page, len(pages)-1))
        nav = []
        if page > 0: nav.append(button('Previous', f'admin_stock_page_{page-1}'))
        if page+1 < len(pages): nav.append(button('Next', f'admin_stock_page_{page+1}'))
        kb = ([nav] if nav else []) + [[button('Export TXT (ACTIVE & SOLD)', 'admin_export_keys_txt')], [back_button('admin_back_panel')]]
        await query.edit_message_text(f"🔍 <b>KEY STOCK</b> — {page+1}/{len(pages)}\n━━━━━━━━━━━━━━━━━━━━\n\n" + pages[page], parse_mode='HTML', reply_markup=InlineKeyboardMarkup(kb))

    elif data == "admin_rem_keys":
        cursor.execute("""
            SELECT DISTINCT products.pid, products.name FROM keys
            JOIN products ON keys.product_pid = products.pid ORDER BY products.name
        """)
        prods = cursor.fetchall()
        if not prods:
            await query.edit_message_text("🗑️ **Remove Keys**\n\n⚠️ No keys found.", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = [[button(f"📦 {p[1]}", f"remkeyprod_{p[0]}")] for p in prods]
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("🗑️ **Select Product to remove keys from:**", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("remkeyprod_"):
        pid = data.split("_", 1)[1]
        cursor.execute("SELECT name FROM products WHERE pid = ?", (pid,))
        prod_row = cursor.fetchone()
        prod_name = escape_markdown(prod_row[0]) if prod_row else escape_markdown(pid)
        cursor.execute("SELECT DISTINCT duration FROM keys WHERE product_pid = ?", (pid,))
        durations = [r[0] for r in cursor.fetchall()]
        durations = sorted(durations, key=parse_duration_hours)
        if not durations:
            await query.edit_message_text(f"🗑️ **{prod_name}**\n\n⚠️ No keys found.", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup([[back_button("admin_rem_keys")]]))
            return
        context.user_data['remkey_pid'] = pid
        context.user_data['remkey_durations'] = durations
        keyboard = [[button(f"⏱️ {d}", f"remkeydur_{i}")] for i, d in enumerate(durations)]
        total_product_keys = cursor.execute("SELECT COUNT(*) FROM keys WHERE product_pid=?", (pid,)).fetchone()[0]
        keyboard.insert(0, [button(f"🗑️ Remove ALL {total_product_keys} Keys From This Product", "remkeyproductall_confirm", style="danger")])
        keyboard.append([back_button("admin_rem_keys")])
        await query.edit_message_text(f"🗑️ **{prod_name}**\n\nSelect Plan/Duration:", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("remkeydur_"):
        idx = int(data.split("_", 1)[1])
        pid = context.user_data.get('remkey_pid')
        durations = context.user_data.get('remkey_durations', [])
        if pid is None or idx >= len(durations):
            await query.answer("❌ Session expired, please try again.", show_alert=True)
            return
        duration = durations[idx]
        context.user_data['remkey_selected_dur'] = duration
        cursor.execute("SELECT name FROM products WHERE pid = ?", (pid,))
        prod_row = cursor.fetchone()
        prod_name = escape_markdown(prod_row[0]) if prod_row else escape_markdown(pid)
        safe_duration = escape_markdown(duration)
        cursor.execute("SELECT id, key_value FROM keys WHERE product_pid = ? AND duration = ? ORDER BY id", (pid, duration))
        keys_rows = cursor.fetchall()
        if not keys_rows:
            await query.edit_message_text(f"🗑️ **{prod_name}** | ⏱️ **{safe_duration}**\n\n⚠️ No keys found.", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup([[back_button(f"remkeyprod_{pid}")]]))
            return
        text = f"🗑️ **REMOVE KEYS**\n📦 **Product:** {prod_name}\n⏱️ **Plan:** {safe_duration}\n━━━━━━━━━━━━━━━━━━━━\n\n"
        keyboard = []
        for k in keys_rows:
            key_id, key_val = k
            text += f"🔑 `{key_val}`\n"
            keyboard.append([button(f"❌ Remove Now — {key_val[:20]}", f"remkeydel_{key_id}")])
            if len(text) > 3500:
                text += "\n*(List truncated — remove some keys and refresh)*"
                break
        keyboard.insert(0, [button(f"🗑️ Remove ALL {len(keys_rows)} Keys", "remkeyall_confirm")])
        keyboard.append([back_button(f"remkeyprod_{pid}")])
        await query.edit_message_text(text, parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "remkeyproductall_confirm":
        pid = context.user_data.get('remkey_pid')
        if not pid:
            await query.answer("Session expired. Select the product again.", show_alert=True)
            return
        row = cursor.execute("SELECT name FROM products WHERE pid=?", (pid,)).fetchone()
        if not row:
            await query.answer("Product not found.", show_alert=True)
            return
        count = cursor.execute("SELECT COUNT(*) FROM keys WHERE product_pid=?", (pid,)).fetchone()[0]
        await query.edit_message_text(
            f"⚠️ Remove ALL {count} keys from product '{row[0]}' across every plan?\n\nThis cannot be undone.",
            reply_markup=InlineKeyboardMarkup([
                [button("✅ Confirm Remove All Product Keys", "remkeyproductall_execute", style="danger")],
                [back_button(f"remkeyprod_{pid}", "Cancel")]
            ])
        )

    elif data == "remkeyproductall_execute":
        pid = context.user_data.get('remkey_pid')
        if not pid:
            await query.answer("Session expired. Select the product again.", show_alert=True)
            return
        with DB_LOCK:
            cursor.execute("DELETE FROM keys WHERE product_pid=?", (pid,))
            removed = cursor.rowcount
            conn.commit()
        context.user_data.pop('remkey_selected_dur', None)
        context.user_data.pop('remkey_durations', None)
        await query.edit_message_text(
            f"✅ Removed {removed} keys from this product across all plans.",
            reply_markup=InlineKeyboardMarkup([[back_button(f"remkeyprod_{pid}", "Back to Product")]])
        )

    elif data == "remkeyall_confirm":
        pid = context.user_data.get('remkey_pid')
        duration = context.user_data.get('remkey_selected_dur')
        if not pid or duration is None:
            await query.answer("Session expired. Select the product again.", show_alert=True)
            return
        count = cursor.execute("SELECT COUNT(*) FROM keys WHERE product_pid=? AND duration=?", (pid, duration)).fetchone()[0]
        await query.edit_message_text(
            f"⚠️ Delete ALL {count} keys for this product and plan? This cannot be undone.",
            reply_markup=InlineKeyboardMarkup([
                [button("Confirm Delete All", "remkeyall_execute", style="danger")],
                [back_button(f"remkeyprod_{pid}", "Cancel")]
            ]))

    elif data == "remkeyall_execute":
        pid = context.user_data.get('remkey_pid')
        duration = context.user_data.get('remkey_selected_dur')
        if not pid or duration is None:
            await query.answer("Session expired.", show_alert=True)
            return
        cursor.execute("DELETE FROM keys WHERE product_pid=? AND duration=?", (pid, duration))
        removed = cursor.rowcount
        conn.commit()
        context.user_data.pop('remkey_selected_dur', None)
        await query.edit_message_text(
            f"✅ Removed {removed} keys from the selected product and plan.",
            reply_markup=InlineKeyboardMarkup([[back_button(f"remkeyprod_{pid}")]]))

    elif data.startswith("remkeydel_"):
        key_id = data.split("_", 1)[1]
        cursor.execute("SELECT product_pid, duration, key_value FROM keys WHERE id = ?", (key_id,))
        krow = cursor.fetchone()
        if not krow:
            await query.answer("❌ Already removed!", show_alert=True)
        else:
            cursor.execute("DELETE FROM keys WHERE id = ?", (key_id,))
            conn.commit()
            await query.answer("✅ Key removed!", show_alert=True)
        pid = context.user_data.get('remkey_pid')
        duration = context.user_data.get('remkey_selected_dur')
        if not pid or not duration:
            await refresh_admin_panel(context, query)
            return
        cursor.execute("SELECT name FROM products WHERE pid = ?", (pid,))
        prod_row = cursor.fetchone()
        prod_name = escape_markdown(prod_row[0]) if prod_row else escape_markdown(pid)
        safe_duration = escape_markdown(duration)
        cursor.execute("SELECT id, key_value FROM keys WHERE product_pid = ? AND duration = ? ORDER BY id", (pid, duration))
        keys_rows = cursor.fetchall()
        if not keys_rows:
            await query.edit_message_text(f"🗑️ **{prod_name}** | ⏱️ **{safe_duration}**\n\n⚠️ No keys found.", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup([[back_button(f"remkeyprod_{pid}")]]))
            return
        text = f"🗑️ **REMOVE KEYS**\n📦 **Product:** {prod_name}\n⏱️ **Plan:** {safe_duration}\n━━━━━━━━━━━━━━━━━━━━\n\n"
        keyboard = []
        for k in keys_rows:
            k_id, k_val = k
            text += f"🔑 `{k_val}`\n"
            keyboard.append([button(f"❌ Remove Now — {k_val[:20]}", f"remkeydel_{k_id}")])
            if len(text) > 3500:
                text += "\n*(List truncated — remove some keys and refresh)*"
                break
        keyboard.append([back_button(f"remkeyprod_{pid}")])
        await query.edit_message_text(text, parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "admin_prod_links" or data.startswith("admin_prod_links_page_"):
        # Keep each response below Telegram's message/keyboard limits.
        page = 0
        if data.startswith("admin_prod_links_page_"):
            try:
                page = max(0, int(data.rsplit("_", 1)[-1]))
            except ValueError:
                page = 0
        cursor.execute("SELECT pid, name FROM products ORDER BY sort_order, name")
        prods = cursor.fetchall()
        per_page = 8
        pages = max(1, (len(prods) + per_page - 1) // per_page)
        page = min(page, pages - 1)
        username = (context.bot.username or "").lstrip("@")
        if not username:
            me = await context.bot.get_me()
            username = me.username
        text = ("🔗 <b>PRODUCT DEEP LINKS</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n\n"
                "Tap a product button to open its direct link.\n"
                "You can also copy the URL below.\n\n")
        keyboard = []
        for pid, name in prods[page * per_page:(page + 1) * per_page]:
            link = f"https://t.me/{username}?start=prod_{pid}"
            # Telegram deep-link payloads only support A-Z, a-z, 0-9, _ and -.
            if not re.fullmatch(r"[A-Za-z0-9_-]{1,64}", f"prod_{pid}"):
                text += f"⚠️ {html.escape(str(name))}: invalid PID for Telegram deep link\n\n"
                continue
            text += (f"📦 <b>{html.escape(str(name))}</b>\n"
                     f"<code>{html.escape(link)}</code>\n\n")
            keyboard.append([url_button(f"🔗 {str(name)[:35]}", link)])
        if not prods:
            text += "❌ No products found. Add products first."
        navigation = []
        if page:
            navigation.append(button("⬅️ Previous", f"admin_prod_links_page_{page - 1}"))
        if page + 1 < pages:
            navigation.append(button("Next ➡️", f"admin_prod_links_page_{page + 1}"))
        if navigation:
            keyboard.append(navigation)
        keyboard.append([back_button("admin_back_panel")])
        text += f"\nPage {page + 1}/{pages}"
        await query.edit_message_text(text, parse_mode="HTML",
                                      reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "admin_stock_out_products":
        cursor.execute("SELECT pid, name, COALESCE(is_stock_out,0) FROM products ORDER BY sort_order,name")
        products = cursor.fetchall()
        keyboard = [[button(("🔴 " if out else "🟢 ") + str(name), f"stockout_product_{pid}")]
                    for pid, name, out in products]
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("📦 STOCK MANAGEMENT\n\nChoose a product to control its full stock or individual plans.",
                                      reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("stockout_product_") or data.startswith("stockout_toggle_") or data.startswith("stockout_plan_"):
        if data.startswith("stockout_plan_"):
            plan_id = int(data[len("stockout_plan_"):])
            row = cursor.execute("SELECT product_pid,COALESCE(is_stock_out,0) FROM plans WHERE id=?", (plan_id,)).fetchone()
            if not row:
                await query.answer("Plan not found", show_alert=True)
                return
            pid = row[0]
            cursor.execute("UPDATE plans SET is_stock_out=? WHERE id=?", (0 if row[1] else 1, plan_id))
            conn.commit()
        elif data.startswith("stockout_toggle_"):
            pid = data[len("stockout_toggle_"):]
            row = cursor.execute("SELECT COALESCE(is_stock_out,0) FROM products WHERE pid=?", (pid,)).fetchone()
            if not row:
                await query.answer("Product not found", show_alert=True)
                return
            cursor.execute("UPDATE products SET is_stock_out=? WHERE pid=?", (0 if row[0] else 1, pid))
            conn.commit()
        else:
            pid = data[len("stockout_product_"):]
        product = cursor.execute("SELECT name,COALESCE(is_stock_out,0) FROM products WHERE pid=?", (pid,)).fetchone()
        if not product:
            await query.answer("Product not found", show_alert=True)
            return
        plans = cursor.execute("SELECT id,duration,COALESCE(is_stock_out,0) FROM plans WHERE product_pid=?", (pid,)).fetchall()
        keyboard = [[button("🟢 Restore Entire Product" if product[1] else "🔴 Stock Out Entire Product", f"stockout_toggle_{pid}")]]
        for plan_id, duration, out in sorted(plans, key=lambda x: parse_duration_hours(x[1])):
            keyboard.append([button(("🔴 " if out else "🟢 ") + str(duration) + (" — Restore" if out else " — Stock Out"), f"stockout_plan_{plan_id}")])
        keyboard.append([back_button("admin_stock_out_products")])
        await query.edit_message_text(f"📦 {product[0]}\n\nEntire product: {'OUT OF STOCK' if product[1] else 'Enabled'}\n\nToggle a plan below. Stock-out prevents purchase without deducting wallet balance.",
                                      reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "admin_maintenance_prod":
        cursor.execute("SELECT pid, name, is_maintenance FROM products ORDER BY sort_order, name")
        prods = cursor.fetchall()
        if not prods:
            await query.edit_message_text("No products found.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = []
        for p in prods:
            pid, pname, in_maint = p[0], p[1], (len(p) > 2 and p[2])
            label = f"🛠 {pname} (Under Maintenance)" if in_maint else f"✅ {pname} (Active)"
            keyboard.append([button(label, f"toggle_maint_{pid}", style=("danger" if in_maint else "success"))])
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("🛠 **Select a product to toggle Maintenance Mode:**", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("toggle_maint_"):
        pid = data.split("_", 2)[2]
        cursor.execute("SELECT name, is_maintenance FROM products WHERE pid = ?", (pid,))
        row = cursor.fetchone()
        if not row:
            await query.answer("❌ Product not found!", show_alert=True)
            return
        new_state = 0 if row[1] else 1
        cursor.execute("UPDATE products SET is_maintenance = ? WHERE pid = ?", (new_state, pid))
        conn.commit()
        if new_state:
            await query.answer(f"🛠 {row[0]} set to Maintenance!", show_alert=True)
        else:
            await query.answer(f"✅ {row[0]} is Active again!", show_alert=True)
        await refresh_admin_panel(context, query)

    elif data == "admin_set_group_link":
        await query.answer("Product group links have been removed.", show_alert=True)
        return
        cursor.execute("SELECT pid, name, group_link FROM products ORDER BY sort_order, name")
        prods = cursor.fetchall()
        if not prods:
            await query.edit_message_text("No products found.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = []
        for p in prods:
            pid, pname = p[0], p[1]
            has_link = len(p) > 2 and p[2]
            label = f"🔗 {pname} (Set)" if has_link else f"➕ {pname} (Not Set)"
            keyboard.append([button(label, f"grplink_prod_{pid}")])
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("🔗 **Select a product to set its Group/Updates Link:**", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("grplink_prod_"):
        pid = data.split("_", 2)[2]
        cursor.execute("SELECT name, group_link FROM products WHERE pid = ?", (pid,))
        row = cursor.fetchone()
        if not row:
            await query.answer("❌ Product not found!", show_alert=True)
            return
        context.user_data['grplink_pid'] = pid
        context.user_data['state'] = 'WAIT_GROUP_LINK'
        curr = row[1] if len(row) > 1 and row[1] else "Not Set"
        # Use plain text here: product names and invite links can contain characters
        # that break Telegram's legacy Markdown parser (e.g. ~, _, +).
        await query.edit_message_text(
            f"🔗 SET GROUP LINK — {row[0]}\n\n"
            f"Current Link: {curr}\n\n"
            f"Send the Telegram group/channel invite link.\n"
            f"Example: https://t.me/+InviteCode\n\n"
            f"To remove the saved link, send: clear",
            reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_set_prod_video":
        cursor.execute("SELECT pid, name, demo_video FROM products ORDER BY sort_order, name")
        prods = cursor.fetchall()
        if not prods:
            await query.edit_message_text("No products found.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = []
        for p in prods:
            pid, pname = p[0], p[1]
            has_vid = len(p) > 2 and p[2]
            label = f"🎥 {pname} (Set)" if has_vid else f"➕ {pname} (Not Set)"
            keyboard.append([button(label, f"prodvideo_prod_{pid}")])
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("🎥 **Select a product to set its Gameplay Video:**", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("prodvideo_prod_"):
        pid = data.split("_", 2)[2]
        cursor.execute("SELECT name, demo_video FROM products WHERE pid = ?", (pid,))
        row = cursor.fetchone()
        if not row:
            await query.answer("❌ Product not found!", show_alert=True)
            return
        context.user_data['prodvideo_pid'] = pid
        context.user_data['state'] = 'WAIT_PROD_VIDEO_LINK'
        curr_set = bool(len(row) > 1 and row[1])
        await query.edit_message_text(
            f"🎥 **SET DEMO VIDEO — {escape_markdown(row[0])}**\n\n"
            f"Current Video: {'Set ✅' if curr_set else 'Not Set'}\n\n"
            f"➡️ Send a video directly here to save it for users.\n"
            f"You can also send a Telegram video post link (https://t.me/channel/123).\n"
            f"Private posts require viewers to have access.\n"
            f"*(Send `clear` to remove the current video)*",
            parse_mode="Markdown",
            reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_search_user_pricing":
        context.user_data['state'] = 'WAIT_PRICING_USER_LOOKUP'
        await query.edit_message_text(
            "🔎 USER PRICING LOOKUP\n━━━━━━━━━━━━━━━━━━━━\n\n"
            "Send the customer's Telegram User ID.\n"
            "I will show every product and plan with the actual price that this user would pay, "
            "including custom price and active offers.",
            reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_set_custom_price":
        cursor.execute("SELECT pid, name FROM products ORDER BY sort_order, name")
        prods = cursor.fetchall()
        if not prods:
            await query.edit_message_text("No products found.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = [[button(f"📦 {p[1]}", f"custprice_prod_{p[0]}")] for p in prods]
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("💵 **Select Product for Custom Price:**", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("custprice_prod_"):
        pid = data.split("_", 2)[2]
        cursor.execute("SELECT id, duration, price, reseller_price FROM plans WHERE product_pid = ?", (pid,))
        plans = cursor.fetchall()
        plans = sorted(plans, key=lambda p: parse_duration_hours(p[1]))
        if not plans:
            await query.edit_message_text("No plans found for this product.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = [[button(f"⏱️ {pl[1]} (N ₹{pl[2]:.2f} / R ₹{pl[3]:.2f})", f"custprice_plan_{pl[0]}")] for pl in plans]
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("Select Plan:", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("custprice_plan_"):
        plan_id = data.split("_", 2)[2]
        context.user_data['custprice_plan_id'] = plan_id
        context.user_data['state'] = 'WAIT_CUSTOM_PRICE_INPUT'
        cursor.execute("SELECT products.name, plans.duration, plans.price, plans.reseller_price FROM plans JOIN products ON plans.product_pid = products.pid WHERE plans.id = ?", (plan_id,))
        prow = cursor.fetchone()
        info = ""
        if prow:
            info = (
                f"📦 **Product:** {escape_markdown(prow[0])}\n"
                f"⏱️ **Plan:** {escape_markdown(prow[1])}\n"
                f"💵 **Current Normal price:** ₹{prow[2]:.2f}\n"
                f"👑 **Current Reseller price:** ₹{prow[3]:.2f}\n\n"
            )
        await query.edit_message_text(
            f"💵 **SET CUSTOM PRICE**\n━━━━━━━━━━━━━━━━━━━━\n\n{info}"
            "➡️ Send **User ID** and **Price** separated by a space:\n*(Example: `123456789 25`)*",
            parse_mode="Markdown", reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_rem_custom_price":
        cursor.execute("""
            SELECT DISTINCT products.pid, products.name FROM custom_prices
            JOIN plans ON custom_prices.plan_id = plans.id
            JOIN products ON plans.product_pid = products.pid ORDER BY products.name
        """)
        prods = cursor.fetchall()
        if not prods:
            await query.edit_message_text("No custom prices set for any product yet.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = [[button(f"📦 {p[1]}", f"remcustprice_prod_{p[0]}")] for p in prods]
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("🗑️ **Select Product to view/remove Custom Prices:**", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("remcustprice_prod_"):
        pid = data.split("_", 2)[2]
        cursor.execute("""
            SELECT DISTINCT plans.id, plans.duration FROM plans
            JOIN custom_prices ON custom_prices.plan_id = plans.id
            WHERE plans.product_pid = ?
        """, (pid,))
        plans = cursor.fetchall()
        plans = sorted(plans, key=lambda p: parse_duration_hours(p[1]))
        if not plans:
            await query.edit_message_text("No custom prices set for this product's plans.", reply_markup=InlineKeyboardMarkup([[back_button("admin_rem_custom_price")]]))
            return
        keyboard = [[button(f"⏱️ {pl[1]}", f"remcustprice_plan_{pl[0]}")] for pl in plans]
        keyboard.append([back_button("admin_rem_custom_price")])
        await query.edit_message_text("Select Plan:", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("remcustprice_plan_"):
        plan_id = data.split("_", 2)[2]
        cursor.execute("""
            SELECT products.pid, products.name, plans.duration FROM plans
            JOIN products ON plans.product_pid = products.pid WHERE plans.id = ?
        """, (plan_id,))
        plan_info = cursor.fetchone()
        pid = plan_info[0] if plan_info else None
        prod_name = escape_markdown(plan_info[1]) if plan_info else "Unknown"
        plan_dur = escape_markdown(plan_info[2]) if plan_info else "Unknown"
        back_cb = f"remcustprice_prod_{pid}" if pid else "admin_rem_custom_price"
        cursor.execute("""
            SELECT custom_prices.id, custom_prices.user_id, custom_prices.price, users.full_name, users.username
            FROM custom_prices LEFT JOIN users ON custom_prices.user_id = users.user_id
            WHERE custom_prices.plan_id = ? ORDER BY custom_prices.id DESC
        """, (plan_id,))
        rows = cursor.fetchall()
        if not rows:
            await query.edit_message_text("No custom prices set for this plan.", reply_markup=InlineKeyboardMarkup([[back_button(back_cb)]]))
            return
        text = f"🗑️ **CUSTOM PRICES**\n📦 **Product:** {prod_name}\n⏱️ **Plan:** {plan_dur}\n━━━━━━━━━━━━━━━━━━━━\n\n"
        keyboard = []
        for r in rows:
            cp_id, uid, price, fname, uname = r
            display_name = escape_markdown(fname) if fname else "N/A"
            display_uname = f"@{escape_markdown(uname)}" if uname else "N/A"
            text += f"👤 **Name:** {display_name}\n🏷️ **Username:** {display_uname}\n🆔 **User ID:** `{uid}`\n💵 **Price:** ₹{price:.2f}\n------------------------------------\n"
            keyboard.append([button(f"❌ @{uname or 'unknown'} | {uid} (₹{price:.2f})", f"remcustprice_del_{cp_id}")])
        keyboard.append([back_button(back_cb)])
        await query.edit_message_text(text, parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("remcustprice_del_"):
        cp_id = data.split("_", 2)[2]
        cursor.execute("SELECT plan_id, user_id, price FROM custom_prices WHERE id = ?", (cp_id,))
        cp_row = cursor.fetchone()
        if not cp_row:
            await query.answer("❌ Already removed!", show_alert=True)
            return
        plan_id, removed_uid, removed_price = cp_row
        cursor.execute("DELETE FROM custom_prices WHERE id = ?", (cp_id,))
        conn.commit()
        await query.answer(f"✅ Custom price removed for user {removed_uid}!", show_alert=True)
        await refresh_admin_panel(context, query)

    elif data == "admin_set_payment":
        await show_payment_settings(query)

    elif data == "admin_toggle_payment_maintenance":
        new_state = not is_payment_maintenance()
        set_payment_maintenance(new_state)
        await _safe_manualdep_alert(
            query,
            "🛠 Payment Maintenance ENABLED — Add Balance / Product Buy / Reseller QR is now blocked!" if new_state
            else "✅ Payment Maintenance DISABLED — payments are live again!")
        await show_payment_settings(query)

    elif data == "admin_switch_provider":
        current = get_payment_provider()
        new_provider = "paytm" if current == "fampay" else "fampay"
        set_payment_provider(new_provider)
        await _safe_manualdep_alert(query, f"✅ Payment gateway switched to {new_provider.upper()}!")
        await show_payment_settings(query)

    elif data == "admin_input_upi":
        context.user_data['state'] = 'WAIT_UPI_ID'
        await query.edit_message_text("➡️ Send your new FamPay UPI ID:\n(Example: yourname@fam)", reply_markup=cancel_button_keyboard())

    elif data == "admin_input_fampay_key":
        context.user_data['state'] = 'WAIT_FAMPAY_KEY'
        await query.edit_message_text("➡️ Send your new FamPay API Key:", reply_markup=cancel_button_keyboard())

    elif data == "admin_input_paytm_api_key":
        context.user_data['state'] = 'WAIT_PAYTM_API_KEY'
        await query.edit_message_text("➡️ Send your new Paytm API Key:", reply_markup=cancel_button_keyboard())

    elif data == "admin_input_paytm_upi":
        context.user_data['state'] = 'WAIT_PAYTM_UPI'
        await query.edit_message_text("➡️ Send your new Paytm Merchant UPI ID:\n(Example: paytm.s1zxmoz@pty)", reply_markup=cancel_button_keyboard())

    elif data == "admin_input_paytm_mid":
        context.user_data['state'] = 'WAIT_PAYTM_MID'
        await query.edit_message_text("➡️ Send your new Paytm Merchant ID:", reply_markup=cancel_button_keyboard())

    elif data == "admin_input_paytm_mkey":
        context.user_data['state'] = 'WAIT_PAYTM_MKEY'
        await query.edit_message_text("➡️ Send your new Paytm Merchant Key:", reply_markup=cancel_button_keyboard())

    elif data == "admin_brand_store":
        context.user_data['state'] = 'WAIT_BRAND_STORE'
        await query.edit_message_text('Send your new Store Name (2–70 characters). This will appear in bot messages.', reply_markup=cancel_button_keyboard())

    elif data == "admin_brand_username":
        actual = (context.bot.username or '').lstrip('@')
        if actual:
            set_setting('bot_public_username', actual)
        await query.edit_message_text('🤖 Bot Username: @' + (actual or 'Unavailable') + '\n\nTelegram usernames can only be changed through @BotFather. After changing it there, reopen this page to refresh.', reply_markup=InlineKeyboardMarkup([[back_button('admin_menu_settings')]]))

    elif data == "admin_toggle_manual_only":
        if os.getenv("STORE_CHILD_BOT"):
            await query.answer("Change this from parent Manage Bots.", show_alert=True)
            return
        new_manual = not manual_only_mode()
        set_setting('manual_only_mode', '1' if new_manual else '0')
        await reopen_admin_panel(update, context, '✅ Manual-only mode enabled. API purchases are disabled.' if new_manual else '✅ Manual-only mode disabled. Preset API settings restored.')

    elif data in ("admin_toggle_api_provider", "admin_set_store_api", "admin_input_store_api"):
        await generic_api_callback(update, context)

    elif data == "admin_set_ai_key":
        key_disp = mask_secret(get_ai_api_key())
        text = (
            f"🤖 **SET AI API KEY (Gemini)** 🤖\n"
            f"━━━━━━━━━━━━━━━━━━━━\n\n"
            f"🔑 Current Key: `{key_disp}`\n\n"
            f"➡️ Send your new Google Gemini API Key.\n"
            f"_(Get one free at https://aistudio.google.com/apikey — it starts with `AIzaSy` or `AQ.`)_"
        )
        context.user_data['state'] = 'WAIT_AI_KEY_INPUT'
        await query.edit_message_text(text, parse_mode="Markdown", reply_markup=cancel_button_keyboard())

    elif data == "admin_set_reseller_price" or data.startswith("reseller_price_page_"):
        page = int(data.rsplit("_", 1)[-1]) if data.startswith("reseller_price_page_") else 0
        await show_admin_price_plans(query, reseller=True, page=page)

    elif data.startswith("set_plan_reseller_"):
        plan_id = int(data.rsplit("_", 1)[1])
        await show_price_currency_menu(query, plan_id, True)

    elif data == "admin_set_upgrade_price":
        curr = get_reseller_price()
        context.user_data['state'] = 'WAIT_RESELLER_UPGRADE_PRICE'
        await query.edit_message_text(
            f"💎 **SET RESELLER UPGRADE PRICE**\n\n"
            f"Current Upgrade Price: ₹{curr:.2f}\n\n"
            f"➡️ Send new upgrade price:\n*(Example: `449`)*",
            parse_mode="Markdown",
            reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_add_reseller":
        context.user_data['state'] = 'WAIT_ADD_RESELLER_ID'
        await query.edit_message_text("➡️ Send User ID to promote to Reseller:", parse_mode="Markdown", reply_markup=cancel_button_keyboard())

    elif data == "admin_rem_reseller":
        context.user_data['state'] = None
        rows = cursor.execute("SELECT user_id, full_name, username FROM users WHERE is_reseller=1 ORDER BY full_name COLLATE NOCASE, user_id").fetchall()
        keyboard = [[button(f"{(name or 'User')[:25]} | @{(username or 'no_username')[:25]} | {uid}", f"admin_remove_reseller_user_{uid}")] for uid, name, username in rows[:80]]
        keyboard.append([back_button("admin_menu_reseller")])
        await query.edit_message_text("Select a reseller to remove:" if rows else "No active resellers found.", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("admin_remove_reseller_user_"):
        uid = int(data.rsplit("_", 1)[-1])
        with DB_LOCK:
            cur = conn.execute("UPDATE users SET is_reseller=0 WHERE user_id=? AND is_reseller=1", (uid,))
            conn.commit()
        if cur.rowcount:
            try:
                await context.bot.send_message(chat_id=uid, text=build_manual_reseller_removed_text(), parse_mode="HTML")
            except Exception:
                logging.exception("Reseller removal notification failed for %s", uid)
            notice = f"Reseller removed successfully: {uid}"
        else:
            notice = "This user is no longer a reseller."
        rows = conn.execute("SELECT user_id, full_name, username FROM users WHERE is_reseller=1 ORDER BY full_name COLLATE NOCASE, user_id").fetchall()
        keyboard = [[button(f"{(name or 'User')[:25]} | @{(username or 'no_username')[:25]} | {rid}", f"admin_remove_reseller_user_{rid}")] for rid, name, username in rows[:80]]
        keyboard.append([back_button("admin_menu_reseller")])
        await query.edit_message_text(f"{notice}\n\nSelect another reseller:" if rows else f"{notice}\n\nNo active resellers found.", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "admin_my_resellers":
        cursor.execute("SELECT user_id, full_name, username FROM users WHERE is_reseller = 1")
        resellers = cursor.fetchall()
        text = "👥 **MY RESELLERS LIST** 👥\n━━━━━━━━━━━━━━━━━━━━\n\n"
        if not resellers:
            text += "No active resellers found."
        else:
            for r in resellers:
                r_name = escape_markdown(r[1]) if r[1] else "N/A"
                r_uname = f"@{escape_markdown(r[2])}" if r[2] else "N/A"
                text += f"👤 **Name:** {r_name}\n🏷️ **Username:** {r_uname}\n🆔 **ID:** `{r[0]}`\n------------------------------------\n"
        keyboard = [[back_button("admin_back_panel")]]
        await query.edit_message_text(text[:4000], parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "admin_change_price" or data.startswith("normal_price_page_"):
        page = int(data.rsplit("_", 1)[-1]) if data.startswith("normal_price_page_") else 0
        await show_admin_price_plans(query, reseller=False, page=page)

    elif data.startswith("chg_price_"):
        await show_price_currency_menu(query, int(data.rsplit("_", 1)[1]), False)

    elif data.startswith("return_price_"):
        match = re.fullmatch(r"return_price_(\d+)_(normal|reseller)", data)
        if match:
            await show_price_currency_menu(query, int(match.group(1)), match.group(2) == "reseller")
        else:
            await query.answer("Invalid plan", show_alert=True)

    elif data.startswith("price_currency_"):
        parts = data.split("_")
        plan_id, role, currency = int(parts[2]), parts[3], parts[4]
        if role not in ("normal", "reseller") or currency not in ("inr", "usdt"):
            await query.answer("Invalid selection", show_alert=True)
            return
        context.user_data['price_edit_plan'] = plan_id
        context.user_data['price_edit_column'] = ("reseller_usdt_price" if currency == "usdt" else "reseller_price") if role == "reseller" else ("usdt_price" if currency == "usdt" else "price")
        context.user_data['state'] = 'WAIT_SINGLE_CURRENCY_PRICE'
        await query.edit_message_text(f"Enter new {role.title()} {currency.upper()} price:", reply_markup=cancel_button_keyboard())

    elif data == "admin_change_name":
        cursor.execute("SELECT pid, name FROM products ORDER BY sort_order, name")
        prods = cursor.fetchall()
        if not prods:
            await query.edit_message_text("No products found.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = [[button(f"✏️ {p[1]}", f"rename_prod_{p[0]}")] for p in prods]
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("Select Product to Rename:", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("rename_prod_"):
        pid = data.split("_", 2)[2]
        context.user_data['rename_pid'] = pid
        context.user_data['state'] = 'WAIT_NEW_PROD_NAME'
        await query.edit_message_text("➡️ Enter new Product Name:", parse_mode="Markdown", reply_markup=cancel_button_keyboard())

    elif data == "admin_change_pid":
        cursor.execute("SELECT pid, name FROM products ORDER BY sort_order, name")
        prods = cursor.fetchall()
        if not prods:
            await query.edit_message_text("No products found.", reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        keyboard = [[button(f"🆔 {p[1]} ({p[0]})", f"chgpid_prod_{p[0]}")] for p in prods]
        keyboard.append([back_button("admin_back_panel")])
        await query.edit_message_text("🆔 **CHANGE PID**\n\nSelect a product to change its PID:", parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("chgpid_prod_"):
        pid = data.split("chgpid_prod_", 1)[1]
        cursor.execute("SELECT name FROM products WHERE pid = ?", (pid,))
        row = cursor.fetchone()
        if not row:
            await query.answer("❌ Product not found!", show_alert=True)
            return
        context.user_data['chgpid_old_pid'] = pid
        context.user_data['state'] = 'WAIT_NEW_PROD_PID'
        await query.edit_message_text(
            f"🆔 **CHANGE PID — {escape_markdown(row[0])}**\n\n"
            f"Current PID: `{pid}`\n\n"
            f"➡️ Send the new PID:\n*(Example: `DRIP_NONROOT`)*\n\n"
            f"⚠️ Plans and Key stock linked to this product move automatically to the new PID. "
            f"Any deep link using the old PID will stop working — reshare it after changing.",
            parse_mode="Markdown",
            reply_markup=cancel_button_keyboard()
        )

    # ===== PLAN VARIANT ID (API catalog picker) =====
    elif (data == "admin_plan_variant" or data.startswith("admin_pv_list_")) and not os.getenv("STORE_CHILD_BOT"):
        context.user_data['state'] = None
        rows = cursor.execute(
            "SELECT plans.id, products.name, plans.duration, COALESCE(plans.variant_id, '') "
            "FROM plans JOIN products ON plans.product_pid = products.pid"
        ).fetchall()
        rows = sorted(rows, key=lambda r: (r[1].casefold(), parse_duration_hours(r[2])))
        if not rows:
            await safe_edit_message_text(query, "No plans found. Add a plan first.",
                reply_markup=InlineKeyboardMarkup([[back_button("admin_back_panel")]]))
            return
        per_page = 12
        pages = max(1, (len(rows) + per_page - 1) // per_page)
        try:
            page = int(data.rsplit("_", 1)[1]) if data.startswith("admin_pv_list_") else 0
        except (ValueError, IndexError):
            page = 0
        page = max(0, min(page, pages - 1))
        visible = rows[page * per_page:(page + 1) * per_page]
        keyboard = [[button(f"🔗 {r[1]} - {r[2]} — ID: {r[3] or 'Not set'}"[:60],
                            f"admin_pv_plan_{r[0]}")] for r in visible]
        nav = []
        if page:
            nav.append(button("⬅️ Previous", f"admin_pv_list_{page-1}"))
        if page + 1 < pages:
            nav.append(button("Next ➡️", f"admin_pv_list_{page+1}"))
        if nav:
            keyboard.append(nav)
        keyboard.append([back_button("admin_back_panel")])
        await safe_edit_message_text(query,
            "🔗 SET PLAN VARIANT ID\\n━━━━━━━━━━━━━━━━━━━━\\n\\n"
            f"Choose a plan to set its catalog Variant ID.\\nPage {page+1}/{pages}",
            reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("admin_pv_plan_") and not os.getenv("STORE_CHILD_BOT"):
        plan_id = data.split("admin_pv_plan_", 1)[1]
        await render_variant_picker(query, plan_id, 0)

    elif data.startswith("admin_pv_pg_"):
        plan_id, page = data.split("admin_pv_pg_", 1)[1].rsplit("_", 1)
        await render_variant_picker(query, plan_id, int(page))

    elif data.startswith("admin_pv_rf_"):
        plan_id, page = data.split("admin_pv_rf_", 1)[1].rsplit("_", 1)
        await render_variant_picker(query, plan_id, int(page), force=True)

    elif data.startswith("admin_pv_set_"):
        plan_id, cid, page = data.split("admin_pv_set_", 1)[1].split("_")
        if not cid.isdigit():
            await query.answer("Invalid ID.", show_alert=True)
            return
        conflict = variant_id_conflict(plan_id, cid)
        if conflict:
            await query.answer(f"ID #{cid} already belongs to {conflict[0]}. Choose another ID.", show_alert=True)
            return
        cursor.execute("UPDATE plans SET variant_id = ? WHERE id = ?", (cid, plan_id))
        conn.commit()
        await query.answer(f"✅ Variant ID #{cid} selected")
        await render_variant_picker(query, plan_id, int(page))

    elif data.startswith("admin_pv_clr_"):
        plan_id = data.split("admin_pv_clr_", 1)[1]
        cursor.execute("UPDATE plans SET variant_id = '' WHERE id = ?", (plan_id,))
        conn.commit()
        await query.answer("🗑 Variant ID cleared")
        await render_variant_picker(query, plan_id, 0)

    elif data.startswith("admin_pv_man_"):
        plan_id = data.split("admin_pv_man_", 1)[1]
        context.user_data['pv_plan_id'] = plan_id
        context.user_data['state'] = 'WAIT_PLAN_VARIANT_ID'
        await query.edit_message_text(
            "✍️ Send the numeric Variant ID (the catalog #id), e.g. `2`.\nSend `clear` to remove it.",
            parse_mode="Markdown", reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_api_balance":
        await query.edit_message_text("⏳ Checking API balance...")
        ok, val = await get_api_balance()
        msg = f"💰 API BALANCE\n━━━━━━━━━━━━━━━━━━━━\n\n{'₹' + val if ok and val.replace('.', '', 1).isdigit() else val}" if ok else f"❌ {val}"
        await query.edit_message_text(msg, reply_markup=InlineKeyboardMarkup([[back_button("admin_menu_settings")]]))

    elif data.startswith("admin_cat_pg_"):
        page = int(data.split("admin_cat_pg_", 1)[1].split("_")[0])
        force = data.endswith("_r")
        await query.edit_message_text("⏳ Loading catalog...")
        ok, items = await get_api_catalog(force)
        if not ok:
            await query.edit_message_text(f"❌ {items}", reply_markup=InlineKeyboardMarkup([[back_button("admin_menu_settings")]]))
            return
        per = 15
        pages = max(1, (len(items) + per - 1) // per)
        page = max(0, min(page, pages - 1))
        lines = [f"📋 API CATALOG ({len(items)} items) — page {page + 1}/{pages}", "━━━━━━━━━━━━━━━━━━━━", ""]
        for it in items[page * per:(page + 1) * per]:
            pr = f" (₹{it['price']:.2f})" if it['price'] is not None else ""
            lines.append(f"#{it['id']} · {it['name']}{pr}")
        nav = []
        if page > 0:
            nav.append(button("⬅️ Prev", f"admin_cat_pg_{page - 1}"))
        if page < pages - 1:
            nav.append(button("Next ➡️", f"admin_cat_pg_{page + 1}"))
        kb = [nav] if nav else []
        kb.append([button("🔄 Refresh", f"admin_cat_pg_{page}_r")])
        kb.append([back_button("admin_menu_settings")])
        await query.edit_message_text("\n".join(lines), reply_markup=InlineKeyboardMarkup(kb))

    elif data == "admin_lineup_prod":
        context.user_data['state'] = None
        context.user_data['lineup_search'] = ''
        markup, total, page, pages = _product_lineup_keyboard(0, '')
        await query.edit_message_text(
            "↕️ LINE UP PRODUCTS\n━━━━━━━━━━━━━━━━━━━━\n\n"
            "Use ⬆️ / ⬇️ beside each product to move it up or down. "
            "You can also search by product name.", reply_markup=markup)

    elif data == "admin_set_how_video":
        context.user_data['state'] = 'WAIT_HOW_VIDEO_URL'
        await query.edit_message_text("➡️ Send video tutorial URL:\n*(Example: `https://youtube.com/...` or send `clear` to remove)*", parse_mode="Markdown", reply_markup=cancel_button_keyboard())

    elif data in ('admin_balance_confirm', 'admin_balance_cancel'):
        pending = context.user_data.pop('pending_balance_credit', None)
        context.user_data['state'] = None
        if data == 'admin_balance_cancel':
            await query.edit_message_text('❌ Balance credit cancelled. No funds were added.',
                                          reply_markup=InlineKeyboardMarkup([[back_button('admin_menu_balance')]]))
            return
        if not pending:
            await query.edit_message_text('⚠️ Confirmation expired. Start again.',
                                          reply_markup=InlineKeyboardMarkup([[back_button('admin_menu_balance')]]))
            return
        uid, amt, amount_label = pending
        with DB_LOCK:
            conn = get_db_conn()
            with conn:
                cur = conn.execute('UPDATE users SET usdt_balance=ROUND(COALESCE(usdt_balance,0)+?,6) WHERE user_id=?', (amt, uid))
                if cur.rowcount != 1:
                    await query.edit_message_text('❌ User not found. No balance added.')
                    return
            new_bal = wallet_usdt(uid)
            newly_reseller = auto_unlock_reseller(uid)
        if newly_reseller:
            await notify_reseller_admin(context, uid)
            try:
                await context.bot.send_message(chat_id=uid, text=build_manual_reseller_upgrade_text(), parse_mode='HTML')
            except Exception:
                logging.exception('Reseller notification failed')
        try:
            await context.bot.send_message(chat_id=uid, text=build_balance_added_text(amt, new_bal, amount_label), parse_mode='HTML')
        except Exception as exc:
            logging.warning('Balance notification failed for %s: %s', uid, exc)
        await query.edit_message_text(
            f'{custom_emoji("5776375003280838798", "✅")} <b>Balance credited successfully!</b>\n\n'
            f'{custom_emoji("5316992572680320646", "👤")} User: <code>{uid}</code>\n'
            f'{custom_emoji("5974217466270716579", "💎")} Added: <b>₹{float(amount_label):.2f}</b>\n'
            f'{custom_emoji("5879813604068298387", "💼")} New Wallet: <b>₹{new_bal * usdt_rate():.2f}</b>',
            parse_mode='HTML', reply_markup=InlineKeyboardMarkup([[back_button('admin_menu_balance')]]))
        return

    elif data == "admin_add_bal":
        context.user_data['state'] = 'WAIT_ADD_BAL_INPUT'
        await query.edit_message_text("➡️ Send User ID and Amount separated by a space:\n*(Example: `123456789 24` INR)*", parse_mode="Markdown", reply_markup=cancel_button_keyboard())

    elif data == "admin_rem_bal":
        context.user_data['state'] = 'WAIT_REM_BAL_INPUT'
        await query.edit_message_text("➡️ Send User ID and Amount separated by a space:\n*(Example: `123456789 50` INR)*", parse_mode="Markdown", reply_markup=cancel_button_keyboard())

    elif data == "admin_check_bal":
        context.user_data['state'] = 'WAIT_CHECK_BAL_ID'
        await query.edit_message_text("➡️ Send User ID to check balance:", parse_mode="Markdown", reply_markup=cancel_button_keyboard())

    elif data == "admin_create_coupon":
        context.user_data['state'] = 'WAIT_COUPON_PERCENT'
        await query.edit_message_text(
            "🎟️ **CREATE COUPON — Step 1/4**\n\n➡️ Enter discount percentage (1–100).\n*(Example: `15`)*",
            parse_mode="Markdown", reply_markup=cancel_button_keyboard()
        )

    elif data in ("admin_coupon_toggle_list", "admin_coupon_remove_list"):
        await query.answer()
        remove = data.endswith("remove_list")
        rows = get_db_conn().execute("SELECT code,COALESCE(is_active,1) FROM coupons ORDER BY created_at DESC LIMIT 50").fetchall()
        kb = [[button(("🗑 " if remove else ("🟢 " if active else "🔴 ")) + code,
                      ("admin_coupon_remove_" if remove else "admin_coupon_toggle_")+code)] for code,active in rows]
        kb.append([back_button("admin_menu_coupon")])
        await query.edit_message_text("Select coupon to " + ("remove:" if remove else "activate / deactivate:"),reply_markup=InlineKeyboardMarkup(kb))

    elif data.startswith("admin_coupon_preview_"):
        code = data[len("admin_coupon_preview_"):]
        row = get_coupon(code)
        if not row:
            await query.answer("Coupon not found.", show_alert=True)
            return
        code, disc, maxu, used, exp, source, owner_uid = row
        active_row = get_db_conn().execute("SELECT COALESCE(is_active,1) FROM coupons WHERE code=?", (code,)).fetchone()
        active = bool(active_row and active_row[0])
        preview = (
            f"🎟️ <b>COUPON PREVIEW</b>\n━━━━━━━━━━━━━━━━━━━━\n"
            f"🏷️ Code: <code>{html.escape(str(code))}</code>\n"
            f"💸 Discount: <b>{float(disc):g}% OFF</b>\n"
            f"👥 Usage: <b>{used}/{maxu}</b>\n"
            f"⏳ Expires: <b>{html.escape(to_ist_str(exp) if exp else 'No expiry')}</b>\n"
            f"📌 Status: <b>{'ACTIVE' if active else 'INACTIVE'}</b>\n"
            f"👤 Owner: <code>{owner_uid or 'All users'}</code>"
        )
        await query.edit_message_text(preview, parse_mode="HTML", reply_markup=InlineKeyboardMarkup([
            [button("🟢 Activate / Deactivate", f"admin_coupon_toggle_{code}")],
            [button("🗑 Remove Coupon", f"admin_coupon_remove_{code}", style="danger")],
            [back_button("admin_view_coupons")]
        ]))

    elif data.startswith("admin_coupon_toggle_") and data != "admin_coupon_toggle_list":
        code=data[len("admin_coupon_toggle_"):]
        conn=get_db_conn()
        conn.execute("UPDATE coupons SET is_active=CASE WHEN is_active=1 THEN 0 ELSE 1 END WHERE code=?",(code,))
        conn.commit()
        await query.answer("Coupon status updated")
        await query.edit_message_text("✅ Coupon status updated: "+code,reply_markup=InlineKeyboardMarkup([[back_button("admin_coupon_toggle_list")]]))

    elif data.startswith("admin_coupon_remove_") and data != "admin_coupon_remove_list":
        code=data[len("admin_coupon_remove_"):]
        conn=get_db_conn()
        conn.execute("DELETE FROM coupon_uses WHERE code=?", (code,))
        conn.execute("DELETE FROM coupons WHERE code=?", (code,))
        conn.commit()
        await query.answer("Coupon removed")
        await query.edit_message_text("🗑 Coupon removed: "+code,reply_markup=InlineKeyboardMarkup([[back_button("admin_coupon_remove_list")]]))

    elif data == "admin_view_coupons":
        rows = get_db_conn().execute(
            "SELECT code, discount_percent, max_users, used_count, expires_at, source, COALESCE(is_active,1) "
            "FROM coupons ORDER BY created_at DESC LIMIT 30").fetchall()
        text = "🎟️ **COUPON MANAGEMENT — PREVIEW** 🎟️\n━━━━━━━━━━━━━━━━━━━━\n\n"
        kb = []
        if not rows:
            text += "No coupons created yet."
        else:
            for code, disc, maxu, used, exp, src, active in rows:
                status = "ACTIVE" if active else "INACTIVE"
                text += (f"🎫 `{code}` — {float(disc):g}% OFF\n"
                         f"👥 {used}/{maxu} uses | ⏳ {to_ist_str(exp) if exp else 'No expiry'} | {status}\n"
                         "━━━━━━━━━━━━━━━━━━━━\n")
                kb.append([button(f"👁 Preview: {code}", f"admin_coupon_preview_{code}")])
        kb.append([back_button("admin_menu_coupon")])
        await query.edit_message_text(text[:4000], parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(kb))

    elif data == "admin_set_spin_balance":
        s = get_spin_settings()
        context.user_data['state'] = 'WAIT_SPIN_BAL_RANGE'
        await query.edit_message_text(
            f"🎰 **SET SPIN BALANCE RANGE**\n\nCurrent: ₹{s['bal_min']} – ₹{s['bal_max']}\n\n"
            f"➡️ Send the min and max separated by a space:\n*(Example: `0.1 2`)*",
            parse_mode="Markdown", reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_set_spin_coupon":
        s = get_spin_settings()
        context.user_data['state'] = 'WAIT_SPIN_COUPON_RANGE'
        await query.edit_message_text(
            f"🎰 **SET SPIN COUPON % RANGE**\n\nCurrent: {s['coup_min']}% – {s['coup_max']}%\n\n"
            f"➡️ Send the min and max separated by a space:\n*(Example: `2 10`)*",
            parse_mode="Markdown", reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_set_spin_chance":
        s = get_spin_settings()
        better = round(max(0.0, 100 - s['coup_chance'] - s['bal_chance']), 2)
        context.user_data['state'] = 'WAIT_SPIN_CHANCE'
        await query.edit_message_text(
            f"🎰 **SET SPIN WIN CHANCES**\n\n"
            f"Current:\n"
            f"🎫 Chance to win a coupon: {s['coup_chance']}%\n"
            f"💰 Chance to win balance: {s['bal_chance']}%\n"
            f"😅 Better Luck Next Time: {better}%\n\n"
            f"➡️ Send two numbers: `<coupon%> <balance%>`\n"
            f"*(Example: `2 1` — means 2% coupon, 1% balance, 97% better luck)*",
            parse_mode="Markdown", reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_broadcast":
        clear_broadcast_draft(context)
        context.user_data['state'] = 'WAIT_BROADCAST_MODE'
        await query.edit_message_text(
            "📢 BROADCAST TYPE\n━━━━━━━━━━━━━━━━━━━━\n\n"
            "Choose the type first. Nothing will be sent until you confirm.",
            reply_markup=InlineKeyboardMarkup([
                [button("📨 Normal Broadcast", "admin_broadcast_normal")],
                [button("🔗 Inline Button Broadcast", "admin_broadcast_inline")],
                [button("❌ Cancel", "admin_broadcast_cancel")],
            ])
        )

    elif data in ("admin_broadcast_normal", "admin_broadcast_inline"):
        if context.user_data.get('state') != 'WAIT_BROADCAST_MODE':
            await query.answer("Broadcast session expired. Open Broadcast again.", show_alert=True)
            return
        mode = 'inline' if data == 'admin_broadcast_inline' else 'normal'
        context.user_data['broadcast_mode'] = mode
        context.user_data['broadcast_buttons'] = None
        context.user_data['state'] = 'WAIT_BROADCAST_MSG'
        await query.edit_message_text(
            ("🔗 INLINE BUTTON BROADCAST" if mode == 'inline' else "📨 NORMAL BROADCAST")
            + "\n━━━━━━━━━━━━━━━━━━━━\n\n"
            + "Now send your text, photo, video, document or other message.\n"
            + ("Next, you will add URL buttons and choose their styles."
               if mode == 'inline' else "Next, you will preview and confirm without buttons."),
            reply_markup=InlineKeyboardMarkup([[button("❌ Cancel", "admin_broadcast_cancel")]])
        )

    elif data.startswith("broadcast_style_"):
        if context.user_data.get('state') != 'WAIT_BROADCAST_STYLES':
            await query.answer("Broadcast session expired.", show_alert=True)
            return
        style = data.removeprefix('broadcast_style_')
        if style not in ('primary', 'danger', 'success'):
            return
        pending = context.user_data.get('broadcast_pending', [])
        index = context.user_data.get('broadcast_style_index', 0)
        if index >= len(pending):
            return
        pending[index]['style'] = style
        index += 1
        context.user_data['broadcast_style_index'] = index
        if index < len(pending):
            await query.edit_message_text(
                broadcast_style_prompt(pending, index),
                reply_markup=broadcast_style_keyboard())
        else:
            context.user_data['broadcast_pending'] = pending
            context.user_data['state'] = 'WAIT_BROADCAST_LAYOUT'
            await query.edit_message_text(
                "📐 BROADCAST BUTTON LAYOUT\n━━━━━━━━━━━━━━━━━━━━\n\n"
                "Choose how your inline buttons will appear.\n"
                "A demo will be shown before confirmation.",
                reply_markup=InlineKeyboardMarkup([
                    [button('↔️ Zig-Zag', 'broadcast_layout_zigzag', style='primary')],
                    [button('☰ Line to Line', 'broadcast_layout_lines', style='success')],
                    [button('❌ Cancel', 'admin_broadcast_cancel', style='danger')],
                ]))

    elif data in ('broadcast_layout_zigzag', 'broadcast_layout_lines'):
        if context.user_data.get('state') != 'WAIT_BROADCAST_LAYOUT':
            await query.answer('Broadcast session expired.', show_alert=True)
            return
        pending = context.user_data.get('broadcast_pending', [])
        buttons = []
        for x in pending:
            label = _clean_button_label(x['label'])
            if premium_enabled():
                kwargs = {}
                if button_colors_enabled():
                    kwargs['style'] = x['style']
                kwargs['icon_custom_emoji_id'] = x.get('emoji_id') or _broadcast_button_icon(x['label'])
            else:
                kwargs = {}
                label = normal_button_label(label, url=x['url'])
            buttons.append(InlineKeyboardButton(label, url=x['url'], api_kwargs=kwargs))
        if data == 'broadcast_layout_zigzag':
            rows = []
            i, take_two = 0, False
            while i < len(buttons):
                n = 2 if take_two else 1
                rows.append(buttons[i:i+n])
                i += n
                take_two = not take_two
        else:
            rows = [[b] for b in buttons]
        context.user_data['broadcast_buttons'] = rows
        context.user_data['broadcast_layout'] = 'Zig-Zag' if data.endswith('zigzag') else 'Line to Line'
        context.user_data.pop('broadcast_pending', None)
        await show_broadcast_confirmation(context, query.message.chat_id, query=query)


    elif data == "broadcast_confirm":
        if context.user_data.get('state') != 'WAIT_BROADCAST_CONFIRM':
            await query.answer("Confirmation expired.", show_alert=True)
            return
        # Consume confirmation BEFORE any await to prevent double taps from
        # queuing the same message twice.
        context.user_data['state'] = 'BROADCAST_STARTING'
        await query.edit_message_text("✅ Confirmed. Starting broadcast...")
        await start_broadcast_job(context, query.message.chat_id)

    elif data == "broadcast_cancel_confirm":
        clear_broadcast_draft(context)
        await query.edit_message_text("❌ Broadcast cancelled. No messages sent.")

    elif data == "admin_broadcast_cancel":
        clear_broadcast_draft(context)
        await query.answer("❌ Broadcast cancelled.")
        if is_main_admin(user_id):
            await refresh_admin_panel(context, query)
        else:
            try:
                await query.edit_message_text(
                    BROADCAST_ADMIN_PANEL_TEXT,
                    parse_mode="Markdown",
                    reply_markup=InlineKeyboardMarkup(get_broadcast_admin_panel_markup())
                )
            except Exception:
                pass

    elif data == "admin_cancel_flow":
        for k in ('temp_prod_names', 'temp_pid', 'temp_plan_durations',
                  'temp_plan_remotes', 'temp_plan_prices',
                  'temp_coupon_pct', 'temp_coupon_maxu',
                  'apklinks_pid', 'temp_apk_files', 'temp_apk_links', 'temp_apk_video',
                  'chgpid_old_pid', 'pv_plan_id',
                  'prodoffer_pid', 'prodoffer_target', 'prodoffer_pct'):
            context.user_data.pop(k, None)
        context.user_data['state'] = None
        await query.answer("❌ Cancelled.")
        if is_main_admin(user_id):
            await refresh_admin_panel(context, query)
        else:
            try:
                await query.edit_message_text(
                    BROADCAST_ADMIN_PANEL_TEXT,
                    parse_mode="Markdown",
                    reply_markup=InlineKeyboardMarkup(get_broadcast_admin_panel_markup())
                )
            except Exception:
                pass

    elif data == "admin_backup":
        await query.answer("⏳ Creating backup, please wait...")
        try:
            backup_path = await create_backup_zip()
            caption = (
                f"💾 *Backup Ready* 💾\n"
                f"━━━━━━━━━━━━━━━━━━━━\n\n"
                f"This contains all your data — products, plans, key stock, "
                f"custom prices, coupons and settings \\(API keys, UPI, payment config\\) — everything\\.\n\n"
                f"To restore it, use the ♻️ Restore button and send this same file back\\."
            )
            with open(backup_path, "rb") as f:
                await context.bot.send_document(
                    chat_id=ADMIN_ID,
                    document=f,
                    filename=os.path.basename(backup_path),
                    caption=caption,
                    parse_mode="MarkdownV2"
                )
            # Keep the manual backup available locally just like automatic backups.
        except Exception as e:
            logging.error(f"Backup failed: {e}")
            try:
                await context.bot.send_message(chat_id=ADMIN_ID, text=f"❌ Backup failed: {e}")
            except Exception:
                pass
        await refresh_admin_panel(context, query)

    elif data == "admin_restore":
        context.user_data['state'] = 'WAIT_RESTORE_FILE'
        await query.edit_message_text(
            "♻️ *RESTORE FROM BACKUP* ♻️\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            "⚠️ This will OVERWRITE all your current data \\(products, plans, keys, coupons, settings, everything\\) "
            "with the data from the backup file\\. This action cannot be undone\\.\n\n"
            "➡️ Send the backup `\\.zip` file here:",
            parse_mode="MarkdownV2",
            reply_markup=cancel_button_keyboard()
        )

    elif data == "admin_ai_support":
        context.user_data['state'] = 'WAIT_AI_SUPPORT_QUESTION'
        context.user_data['ai_history'] = []
        if get_ai_api_key():
            status = "✅ Real AI is ON — ask anything (panel, bot, coding, business, anything)."
        else:
            status = "⚠️ Basic panel help is available right now. Ask about any admin panel feature below."
        text = (
            "🤖 **AI SUPPORT** 🤖\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{status}\n\n"
            "Type your question and send it. The chat continues until you press Back.\n\n"
            "_Example: `how do I add a product`_\n\nTo update prices, send:\nProduct - drip wire\nPlan - 6 hour\nUsdt normal price - 0.45\nReseller price - 0.20\n\nConfirm the preview to save."
        )
        keyboard = [[back_button("admin_back_panel")]]
        await query.edit_message_text(text, parse_mode="Markdown", reply_markup=InlineKeyboardMarkup(keyboard))



# ============================================================
# TEXT INPUT HANDLER
# ============================================================
import math

# Deterministic admin AI price command: no model-generated SQL or unauthorized writes.
def parse_ai_price_command(message):
    """Return (product, duration, normal, reseller) or None."""
    fields = {}
    for line in message.splitlines():
        m = re.match(r"^\s*(product|plan|(?:usdt\s+)?normal\s+price|reseller\s+price)\s*[:=\-]\s*(.*?)\s*$", line, re.I)
        if m:
            key = re.sub(r"\s+", " ", m.group(1).lower().strip())
            fields[key] = m.group(2).strip()
    normal = fields.get('usdt normal price', fields.get('normal price'))
    if not all((fields.get('product'), fields.get('plan'), normal, fields.get('reseller price'))):
        return None
    try:
        normal, reseller = float(normal), float(fields['reseller price'])
        if not all(map(math.isfinite, (normal, reseller))) or not (0 < normal < 1000000 and 0 < reseller < 1000000):
            raise ValueError
    except ValueError:
        raise ValueError('Both USDT prices must be valid numbers greater than zero.')
    return fields['product'], fields['plan'], normal, reseller


def find_ai_price_plan(product, duration):
    conn = get_db_conn()
    rows = conn.execute('SELECT p.id, x.name, p.duration, p.usdt_price, p.reseller_usdt_price FROM plans p JOIN products x ON x.pid=p.product_pid WHERE lower(trim(x.name))=lower(trim(?)) AND lower(trim(p.duration))=lower(trim(?))', (product, duration)).fetchall()
    if len(rows) == 1:
        return rows[0]
    if len(rows) > 1:
        raise ValueError('Multiple matching plans found. Use Change Product Price manually.')
    raise ValueError('Product or plan not found. Check exact product name and plan duration.')

def broadcast_style_prompt(pending, index):
    """Ask independently for each URL button's colour, in original order."""
    icons = {'primary': '🔵', 'danger': '🔴', 'success': '🟢'}
    lines = [f"🎨 BUTTON {index + 1}/{len(pending)} — SELECT COLOUR", "━━━━━━━━━━━━━━━━━━━━"]
    for n, item in enumerate(pending[:index], 1):
        lines.append(f"✅ {n}. {item['label']} — {icons.get(item.get('style'), '🟢')}")
    item = pending[index]
    lines.extend(["", f"🔗 Button {index + 1}: {item['label']}", f"🌐 {item['url']}", "", "Choose this button's colour below:"])
    return "\n".join(lines)


def broadcast_style_keyboard():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("🔵 Primary", callback_data="broadcast_style_primary")],
        [InlineKeyboardButton("🔴 Danger", callback_data="broadcast_style_danger")],
        [InlineKeyboardButton("🟢 Success", callback_data="broadcast_style_success")],
        [button("❌ Cancel", "admin_broadcast_cancel")],
    ])


def clear_broadcast_draft(context):
    for key in ('broadcast_source', 'broadcast_buttons', 'broadcast_pending', 'broadcast_style_index', 'broadcast_mode', 'broadcast_preview_ok', 'broadcast_layout'):
        context.user_data.pop(key, None)
    context.user_data['state'] = None


async def show_broadcast_confirmation(context, chat_id, query=None):
    """Preview the original text/media with final URL buttons before sending."""
    source = context.user_data.get('broadcast_source')
    if not source:
        await context.bot.send_message(chat_id, "❌ Broadcast source missing. Start again.")
        return
    buttons = context.user_data.get('broadcast_buttons') or []
    markup = InlineKeyboardMarkup(buttons) if buttons else None
    context.user_data['state'] = 'WAIT_BROADCAST_PREVIEW'
    lines = ["📢 BROADCAST CONFIRMATION", "━━━━━━━━━━━━━━━━━━━━", "", "🎨 Button styles & links:", f"📐 Layout: {context.user_data.get('broadcast_layout', 'Line to Line')}"]
    if buttons:
        for row in buttons:
            for b in row:
                extra = b.api_kwargs or {}
                style = extra.get('style', 'success').upper()
                lines.append(f"• {b.text} | {b.url} | {style}" )
    else:
        lines.append('• Normal broadcast (no inline buttons)')
    lines.extend(['', '📎 Original text/photo/video/document is previewed below.', '✅ Confirm sends to all eligible users.', '❌ Cancel sends nothing.'])
    if query:
        await query.edit_message_text('\n'.join(lines))
    else:
        await context.bot.send_message(chat_id, '\n'.join(lines))
    try:
        await context.bot.copy_message(chat_id=chat_id, from_chat_id=source[0],
                                       message_id=source[1], reply_markup=markup)
    except Exception as exc:
        logging.warning('Broadcast preview failed: %s', exc)
        await context.bot.send_message(chat_id, '❌ Preview failed. Broadcast NOT sent. Cancel and try again.')
        return
    context.user_data['state'] = 'WAIT_BROADCAST_CONFIRM'
    await context.bot.send_message(chat_id, 'Send this broadcast?', reply_markup=InlineKeyboardMarkup([
        [button('✅ Confirm', 'broadcast_confirm', style='success'),
         button('❌ Cancel', 'broadcast_cancel_confirm', style='danger')]
    ]))


# Persist each recipient result so a restarted bot continues the same campaign.
_BROADCAST_TASK = None


def _broadcast_tables():
    with DB_LOCK:
        db = get_db_conn()
        db.execute("""CREATE TABLE IF NOT EXISTS broadcast_campaigns (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            source_chat_id INTEGER NOT NULL, source_message_id INTEGER NOT NULL,
            report_chat_id INTEGER NOT NULL, markup_json TEXT,
            status TEXT NOT NULL DEFAULT 'running', created_at TEXT DEFAULT CURRENT_TIMESTAMP
        )""")
        db.execute("""CREATE TABLE IF NOT EXISTS broadcast_recipients (
            campaign_id INTEGER NOT NULL, user_id INTEGER NOT NULL,
            status TEXT NOT NULL DEFAULT 'pending', attempts INTEGER NOT NULL DEFAULT 0,
            PRIMARY KEY(campaign_id, user_id)
        )""")
        db.commit()


def _broadcast_count(campaign_id):
    with DB_LOCK:
        rows = get_db_conn().execute(
            "SELECT status, COUNT(*) FROM broadcast_recipients WHERE campaign_id=? GROUP BY status",
            (campaign_id,)).fetchall()
    return dict(rows)


async def _run_saved_broadcast(bot, campaign_id):
    """Run a persisted campaign in the background with bounded parallel sends.

    Recipient states are marked as `sending` in one DB transaction, then delivery
    happens without holding the SQLite lock. Results are committed in batches so
    the broadcast does not spend most of its time opening/committing transactions.
    Any `sending` rows are reset to pending by resume_pending_broadcasts on restart.
    """
    with DB_LOCK:
        db = get_db_conn()
        campaign = db.execute(
            "SELECT source_chat_id,source_message_id,report_chat_id,markup_json "
            "FROM broadcast_campaigns WHERE id=? AND status='running'",
            (campaign_id,)).fetchone()
        if not campaign:
            return
        src_chat, src_msg, report_chat, markup_json = campaign
        db.execute("UPDATE broadcast_recipients SET status='sending' "
                   "WHERE campaign_id=? AND status='pending'", (campaign_id,))
        db.commit()
        recipients = [r[0] for r in db.execute(
            "SELECT user_id FROM broadcast_recipients "
            "WHERE campaign_id=? AND status='sending' ORDER BY user_id", (campaign_id,)
        ).fetchall()]

    try:
        markup = InlineKeyboardMarkup.de_json(json.loads(markup_json), bot) if markup_json else None
    except Exception:
        logging.exception('Broadcast markup could not be restored; continuing without buttons')
        markup = None

    # Isolated broadcast HTTP pool: bulk traffic cannot consume the main bot's
    # connections. 20 workers + a shared 0.055s gate keeps the campaign near
    # 18 messages/second while leaving headroom for interactive bot traffic.
    worker_count = 20
    send_interval = 0.055
    pace_lock = asyncio.Lock()
    next_send_at = 0.0
    broadcast_sender = ExtBot(
        token=BOT_TOKEN,
        request=HTTPXRequest(connection_pool_size=worker_count + 4, pool_timeout=12.0),
    )
    sender_initialized = False
    queue = asyncio.Queue()
    for uid in recipients:
        queue.put_nowait(uid)

    async def wait_for_send_slot():
        nonlocal next_send_at
        while True:
            async with pace_lock:
                now = time.monotonic()
                if now >= next_send_at:
                    next_send_at = now + send_interval
                    return
                delay = next_send_at - now
            # Never sleep while holding the scheduler lock. This lets another
            # worker apply a Telegram RetryAfter cooldown immediately.
            await asyncio.sleep(delay)

    async def save_results(results):
        if not results:
            return
        with DB_LOCK:
            db = get_db_conn()
            db.executemany(
                "UPDATE broadcast_recipients SET status=?, attempts=attempts+? "
                "WHERE campaign_id=? AND user_id=?",
                [(status, attempts, campaign_id, uid) for uid, status, attempts in results]
            )
            db.commit()

    async def deliver_worker():
        nonlocal next_send_at
        batch = []
        while True:
            try:
                target_id = queue.get_nowait()
            except asyncio.QueueEmpty:
                break
            result = 'failed'
            attempts_used = 0
            try:
                for attempt in range(5):
                    attempts_used += 1
                    try:
                        await wait_for_send_slot()
                        await broadcast_sender.copy_message(
                            chat_id=target_id, from_chat_id=src_chat,
                            message_id=src_msg, reply_markup=markup,
                            connect_timeout=10, read_timeout=20,
                            write_timeout=20, pool_timeout=10
                        )
                        result = 'sent'
                        break
                    except RetryAfter as exc:
                        # Respect Telegram's requested cooldown and retry this user.
                        wait_for = getattr(exc, 'retry_after', 1)
                        try:
                            wait_for = (wait_for.total_seconds()
                                        if hasattr(wait_for, 'total_seconds') else float(wait_for))
                        except (TypeError, ValueError):
                            wait_for = 1.0
                        async with pace_lock:
                            next_send_at = max(next_send_at, time.monotonic() + max(1.0, wait_for) + 0.2)
                    except (TimedOut, NetworkError):
                        if attempt < 4:
                            await asyncio.sleep(min(3.0, 0.3 * (2 ** attempt)))
                    except (Forbidden, BadRequest):
                        # User blocked the bot or Telegram rejected this recipient.
                        break
                    except Exception:
                        logging.exception(
                            'Broadcast delivery error: campaign=%s user=%s', campaign_id, target_id
                        )
                        break
                batch.append((target_id, result, attempts_used))
                # Batch commits reduce SQLite overhead while keeping progress durable.
                if len(batch) >= 25:
                    await save_results(batch)
                    batch.clear()
            finally:
                queue.task_done()
        if batch:
            await save_results(batch)

    try:
        await broadcast_sender.initialize()
        sender_initialized = True
        await asyncio.gather(*(deliver_worker() for _ in range(min(worker_count, max(1, len(recipients))))))
        with DB_LOCK:
            db = get_db_conn()
            # Defensive recovery: no recipient should remain in sending after a normal finish.
            db.execute("UPDATE broadcast_recipients SET status='failed' "
                       "WHERE campaign_id=? AND status='sending'", (campaign_id,))
            db.execute("UPDATE broadcast_campaigns SET status='completed' WHERE id=?", (campaign_id,))
            db.commit()
        counts = _broadcast_count(campaign_id)
        try:
            await bot.send_message(chat_id=report_chat,
                text=(f"✅ Broadcast Completed!\n\n📨 Successful: {counts.get('sent', 0)}\n"
                      f"❌ Failed: {counts.get('failed', 0)}\n"
                      f"👥 Eligible users: {sum(counts.values())}"))
        except Exception:
            logging.exception('Broadcast completion report failed')
    except asyncio.CancelledError:
        # Keep the campaign resumable; unfinished `sending` rows are reset on startup.
        raise
    except Exception:
        logging.exception('Broadcast campaign crashed: %s', campaign_id)
        with DB_LOCK:
            db = get_db_conn()
            db.execute("UPDATE broadcast_recipients SET status='pending' "
                       "WHERE campaign_id=? AND status='sending'", (campaign_id,))
            db.commit()
        raise
    finally:
        if sender_initialized:
            try:
                await broadcast_sender.shutdown()
            except Exception:
                logging.exception('Broadcast HTTP client shutdown failed')


def _launch_broadcast_worker(bot, campaign_id):
    global _BROADCAST_TASK
    if _BROADCAST_TASK is not None and not _BROADCAST_TASK.done():
        return False
    _BROADCAST_TASK = asyncio.create_task(_run_saved_broadcast(bot, campaign_id))
    return True


async def resume_pending_broadcasts(application):
    _broadcast_tables()
    with DB_LOCK:
        db = get_db_conn()
        db.execute("UPDATE broadcast_recipients SET status='pending' WHERE status='sending'")
        db.commit()
        campaigns = db.execute(
            "SELECT id FROM broadcast_campaigns WHERE status='running' ORDER BY id").fetchall()
    if campaigns:
        # Only one active campaign at a time. Process each in original order.
        async def resume_all():
            global _BROADCAST_TASK
            for (campaign_id,) in campaigns:
                await _run_saved_broadcast(application.bot, campaign_id)
        global _BROADCAST_TASK
        _BROADCAST_TASK = asyncio.create_task(resume_all())
        logging.info('Resuming %s unfinished broadcast(s)', len(campaigns))


async def start_broadcast_job(context, report_chat_id):
    source = context.user_data.get('broadcast_source')
    buttons = context.user_data.get('broadcast_buttons')
    if not source:
        return
    _broadcast_tables()
    with DB_LOCK:
        db = get_db_conn()
        running = db.execute("SELECT id FROM broadcast_campaigns WHERE status='running' LIMIT 1").fetchone()
        if running:
            await context.bot.send_message(report_chat_id,
                '⚠️ A previous broadcast is still running/resuming. Wait for it to finish before starting another.')
            return
        markup = InlineKeyboardMarkup(buttons) if buttons else None
        markup_json = json.dumps(markup.to_dict(), ensure_ascii=False) if markup else None
        cur = db.execute(
            'INSERT INTO broadcast_campaigns(source_chat_id,source_message_id,report_chat_id,markup_json) VALUES(?,?,?,?)',
            (source[0], source[1], report_chat_id, markup_json))
        campaign_id = cur.lastrowid
        db.execute("""INSERT INTO broadcast_recipients(campaign_id,user_id)
            SELECT ?,user_id FROM users WHERE COALESCE(is_banned,0)=0""", (campaign_id,))
        db.commit()
        total = db.execute('SELECT COUNT(*) FROM broadcast_recipients WHERE campaign_id=?',
                           (campaign_id,)).fetchone()[0]
    context.user_data.pop('broadcast_source', None)
    context.user_data.pop('broadcast_buttons', None)
    context.user_data.pop('broadcast_mode', None)
    context.user_data['state'] = None
    await context.bot.send_message(report_chat_id,
        f'📢 Broadcast started. Eligible users: {total}\n🔄 If the bot restarts, only pending users will be processed.')
    _launch_broadcast_worker(context.bot, campaign_id)


async def handle_text_inputs(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.message and context.chat_data.get('_last_balance_check_message') == update.message.message_id and context.user_data.get('state') == 'WAIT_CHECK_BAL_ID':
        return
    if update.message and context.user_data.get('state') == 'WAIT_CHECK_BAL_ID':
        context.chat_data['_last_balance_check_message'] = update.message.message_id
    user_id = update.effective_user.id
    state = context.user_data.get('state')
    if state == 'WAIT_CHANNEL_SETTING':
        if not is_main_admin(user_id):
            return
        kind = context.user_data.get('channel_setting_kind')
        field = context.user_data.get('channel_setting_field')
        if kind not in ('public', 'private') or field not in ('id', 'link', 'photo'):
            context.user_data['state'] = None
            return
        msg = update.message
        raw = (msg.text or msg.caption or '').strip()
        if field == 'id':
            if not re.fullmatch(r'-100\d{5,20}', raw):
                await msg.reply_text('❌ Invalid channel ID. Send a numeric ID starting with -100.')
                return
            value = raw
        elif field == 'link':
            if not re.fullmatch(r'https://t\.me/[A-Za-z0-9_+/-]+', raw):
                await msg.reply_text('❌ Send a valid https://t.me/... channel link.')
                return
            value = raw
        else:
            if msg.photo:
                value = msg.photo[-1].file_id
            elif re.match(r'^https://', raw):
                value = raw
            else:
                await msg.reply_text('❌ Send a photo from gallery or a valid HTTPS image / Telegram post link.')
                return
        prefix = 'purchase' if kind == 'public' else 'private_log'
        key = 'purchase_photo_link' if field == 'photo' else prefix + '_channel_' + field
        set_setting(key, value)
        context.user_data['state'] = None
        await msg.reply_text('✅ Saved successfully.\n\nIMPORTANT: Add the bot as an admin in the channel with permission to post messages.', reply_markup=InlineKeyboardMarkup([[button('⚙️ Channel Settings', 'admin_channel_' + kind)]]))
        return
    if state == 'WAIT_DEPOSIT_BONUS':
        if not is_main_admin(user_id):
            return
        raw = (update.message.text or '').strip()
        from decimal import Decimal, InvalidOperation
        parts = raw.split()
        try:
            removing = len(parts) == 2 and parts[0].lower() == 'remove'
            if not (removing or len(parts) == 2):
                raise ValueError()
            amount = Decimal(parts[1] if removing else parts[0])
            bonus = Decimal('0') if removing else Decimal(parts[1])
            if amount <= 0 or bonus < 0 or amount > 1000000 or bonus > 1000000 or amount.as_tuple().exponent < -2 or bonus.as_tuple().exponent < -2:
                raise ValueError()
            ac, bc = int(amount * 100), int(bonus * 100)
        except (ValueError, InvalidOperation):
            await update.message.reply_text('❌ Invalid format. Use: 100 20 or remove 100')
            return
        with DB_LOCK:
            db = get_db_conn()
            if removing:
                db.execute('DELETE FROM deposit_bonuses WHERE amount_cents=?', (ac,))
            else:
                db.execute('INSERT OR REPLACE INTO deposit_bonuses(amount_cents,bonus_cents) VALUES (?,?)', (ac,bc))
            db.commit()
        context.user_data['state'] = None
        await update.message.reply_text(f"✅ {'Removed bonus for' if removing else 'Bonus set for'} ₹{amount:.2f}" + ('' if removing else f' → ₹{amount+bonus:.2f} total credit'))
        return
    if state == 'WAIT_PRODUCT_EMOJI_ID':
        if not is_main_admin(user_id):
            return
        message_text = (update.message.text or update.message.caption or '').strip()
        value = message_text
        if value.lower() != 'clear' and not re.fullmatch(r'\d{1,32}', value):
            # A pasted Telegram Premium/custom emoji carries its emoji ID in
            # MessageEntity.CUSTOM_EMOJI. Prefer that ID over the visible glyph.
            entities = list(update.message.entities or [])
            entities += list(update.message.caption_entities or [])
            custom = next((e.custom_emoji_id for e in entities
                           if getattr(e, 'type', None) == 'custom_emoji'
                           and getattr(e, 'custom_emoji_id', None)), None)
            if custom:
                value = str(custom)
            else:
                # Accept ordinary Unicode emoji (including joined sequences,
                # flags and keycaps), but reject normal words or arbitrary text.
                emoji_chars = []
                for ch in value:
                    cp = ord(ch)
                    category = unicodedata.category(ch)
                    is_keycap_base = (0x30 <= cp <= 0x39 or cp in (0x23, 0x2A)) and '\u20e3' in value
                    if (category in ('So', 'Sk', 'Sm') or is_keycap_base or cp in
                            (0x200D, 0xFE0E, 0xFE0F, 0x20E3) or
                            0x1F1E6 <= cp <= 0x1F1FF or
                            0x1F3FB <= cp <= 0x1F3FF):
                        emoji_chars.append(ch)
                if (not value or len(value) > 64 or
                        len(emoji_chars) != len(value) or not emoji_chars):
                    await update.message.reply_text(
                        '❌ Send a numeric Custom Emoji ID, a direct emoji (🔥/💎), or clear.'
                    )
                    return
                value = 'unicode:' + value
        pid = context.user_data.get('setemoji_pid')
        if not pid:
            context.user_data['state'] = None
            await update.message.reply_text('❌ Session expired. Open Set Emoji again.')
            return
        with DB_LOCK:
            db = get_db_conn()
            db.execute('UPDATE products SET emoji_id=? WHERE pid=?', ('' if value.lower() == 'clear' else value, pid))
            db.commit()
        context.user_data['state'] = None
        context.user_data.pop('setemoji_pid', None)
        await update.message.reply_text('✅ Product emoji updated. It will appear before the product name in Shop Now.')
        return
    if state == 'WAIT_TICKET_REPLY':
        if not is_main_admin(user_id):
            return
        ticket_id = context.user_data.get('reply_ticket_id')
        target_user_id = context.user_data.get('reply_user_id')
        if not ticket_id or not target_user_id:
            await update.message.reply_text("❌ Session expired. Tap Reply to Ticket again.")
            return
        try:
            await context.bot.send_message(
                chat_id=int(target_user_id),
                text=(f'{custom_emoji("5775937998948404844", "💬")} <b>ADMIN REPLIED TO YOUR TICKET</b>\n'
                      '━━━━━━━━━━━━━━━━━━━━\n'
                      f'{custom_emoji("5123359615727174427", "🎫")} <b>Ticket ID:</b> <code>{html.escape(str(ticket_id))}</code>\n'
                      f'{custom_emoji("5985433648810171091", "👨‍💻")} <b>From: ALL STORE SUPPORT</b>\n'
                      '━━━━━━━━━━━━━━━━━━━━\n'
                      f'{custom_emoji("6008104758236156926", "📩")} <b>Admin Message:</b>'),
                parse_mode="HTML")
            await context.bot.copy_message(chat_id=int(target_user_id),
                                           from_chat_id=update.effective_chat.id,
                                           message_id=update.message.message_id)
        except Exception as exc:
            logging.exception("Ticket reply delivery failed: %s", ticket_id)
            await update.message.reply_text(f"❌ Not delivered: {exc}\nSend again to retry.")
            return
        with DB_LOCK:
            get_db_conn().execute('UPDATE tickets SET replied=1, status=? WHERE ticket_id=?', ('answered', ticket_id))
            get_db_conn().commit()
        context.user_data.pop('reply_ticket_id', None)
        context.user_data.pop('reply_user_id', None)
        context.user_data['state'] = None
        await update.message.reply_text(f"✅ Reply delivered to user {target_user_id} (Ticket {ticket_id}).")
        return
    if not state:
        return

    # Check ban for non-admin users
    user_row = get_user(user_id)
    if is_user_banned(user_row) and user_id != ADMIN_ID:
        context.user_data['state'] = None
        await send_banned_notice(update)
        return

    if is_bot_maintenance() and user_id != ADMIN_ID and not is_any_admin(user_id):
        context.user_data['state'] = None
        await send_maintenance_notice(update)
        return

    if state in ('WAIT_GENERIC_PROVIDER', 'WAIT_GENERIC_ROUTE', 'API_WIZARD_TEXT', 'API_ROUTE_VARIANT', 'API_BALANCE_ENDPOINT', 'API_BALANCE_FIELD', 'API_EDIT_KEY'):
        await generic_api_text(update, context, state)
        return

    if state == 'WAIT_BRAND_STORE':
        name = (update.message.text or '').strip()
        if not 2 <= len(name) <= 70 or '<' in name or '>' in name:
            await update.message.reply_text('Please send a store name of 2–70 characters without HTML tags.')
            return
        set_setting('store_display_name', name)
        context.user_data['state'] = None
        await update.message.reply_text('✅ Store name saved: ' + name + '\nIt will be used in outgoing messages.')
        return


    if state == 'WAIT_PRICE_SETUP_PAIR':
        if not is_any_admin(user_id):
            return
        from decimal import Decimal, InvalidOperation
        parts = (update.message.text or '').strip().split()
        try:
            if len(parts) != 2:
                raise ValueError
            amounts = [Decimal(x) for x in parts]
            if any(not x.is_finite() or x <= 0 or x >= 1000000 for x in amounts):
                raise ValueError
        except (ValueError, InvalidOperation):
            await update.message.reply_text("❌ Send exactly two positive USDT prices on separate lines:\n0.24\n0.11")
            return
        plan_id = context.user_data.get('price_setup_plan')
        with DB_LOCK:
            db = get_db_conn()
            row = db.execute("SELECT x.name,p.duration FROM plans p JOIN products x ON x.pid=p.product_pid WHERE p.id=?", (plan_id,)).fetchone()
            if row:
                db.execute("UPDATE plans SET usdt_price=?,reseller_usdt_price=? WHERE id=?", (float(amounts[0]),float(amounts[1]),plan_id))
                db.commit()
        context.user_data.pop('state',None)
        context.user_data.pop('price_setup_plan',None)
        if not row:
            await update.message.reply_text("❌ Plan not found. Please select it again.")
        else:
            await update.message.reply_text(
                f"✅ Prices saved!\n\n📦 {row[0]}\n⏱ {row[1]}\n💎 User: {amounts[0]} USDT\n👑 Reseller: {amounts[1]} USDT\n\nINR price unchanged.",
                reply_markup=InlineKeyboardMarkup([[back_button('admin_price_setup', 'Product Price Setup')], [back_button('admin_menu_pricing', 'Pricing Management')]])
            )
        return

    if state == 'WAIT_SINGLE_CURRENCY_PRICE':
        if not is_any_admin(user_id):
            return
        from decimal import Decimal, InvalidOperation
        try:
            amount = Decimal((update.message.text or '').strip())
            if not amount.is_finite() or amount < 0 or amount >= 1000000:
                raise ValueError
            value = float(amount)
        except (ValueError, InvalidOperation):
            await update.message.reply_text('Enter a valid nonnegative price, e.g. 0.10')
            return
        col = context.user_data.get('price_edit_column')
        if col not in ('price', 'usdt_price', 'reseller_price', 'reseller_usdt_price'):
            await update.message.reply_text('Invalid price field.')
            return
        pid = context.user_data.get('price_edit_plan')
        db = get_db_conn()
        row = db.execute('SELECT product_pid FROM plans WHERE id=?', (pid,)).fetchone()
        if not row:
            await update.message.reply_text('Plan no longer exists.')
            context.user_data['state'] = None
            return
        db.execute(f'UPDATE plans SET {col}=? WHERE id=?', (value, pid))
        db.commit()
        context.user_data['state'] = None
        reseller = col.startswith('reseller_')
        target = 'admin_set_reseller_price' if reseller else 'admin_change_price'
        await update.message.reply_text(
            f'✅ {"Reseller" if reseller else "Product"} {"USDT" if "usdt" in col else "INR"} price updated: ₹{amount:.2f}' if 'usdt' not in col else
            f'✅ {"Reseller" if reseller else "Product"} USDT price updated: {amount:.2f}',
            reply_markup=price_return_keyboard(pid, reseller))
        return

    if state in ('WAIT_USDT_RATE','WAIT_PLAN_USDT_PRICE','WAIT_PLAN_RESELLER_USDT_PRICE'):
        if not is_any_admin(user_id): return
        try:
            val = float(update.message.text.strip())
            if not (0 < val < 1000000) if state == 'WAIT_USDT_RATE' else not (0 <= val < 1000000):
                raise ValueError
        except (ValueError, AttributeError):
            await update.message.reply_text("❌ Enter a valid positive number (plan prices may be zero).")
            return
        if state == 'WAIT_USDT_RATE':
            set_setting('usdt_rate', val)
            context.user_data['state'] = None
            await update.message.reply_text(f"✅ 1 USDT = ₹{val:.2f}")
        elif state == 'WAIT_PLAN_USDT_PRICE':
            context.user_data['temp_usdt_price'] = val
            context.user_data['state'] = 'WAIT_PLAN_RESELLER_USDT_PRICE'
            await update.message.reply_text("Send RESELLER USDT price:")
        else:
            get_db_conn().execute('UPDATE plans SET usdt_price=?, reseller_usdt_price=? WHERE id=?', (context.user_data.pop('temp_usdt_price'), val, context.user_data.pop('usdt_edit_plan')))
            get_db_conn().commit()
            context.user_data['state'] = None
            await update.message.reply_text('✅ Normal and reseller USDT prices saved.')
        return

    # ===== WAIT_ADD_ADMIN_ID =====
    if state == 'WAIT_ADD_ADMIN_ID':
        if not is_main_admin(user_id):
            return
        if not is_main_admin(user_id):
            return
        if not update.message or not update.message.text:
            return
        text = update.message.text.strip()
        try:
            new_admin_id = int(text)
        except ValueError:
            await update.message.reply_text("❌ Invalid User ID. Send a numeric Telegram User ID.")
            return
        if new_admin_id == ADMIN_ID:
            await update.message.reply_text("❌ That's already the main admin.")
            return
        cursor = get_db_conn().cursor()
        cursor.execute("SELECT 1 FROM users WHERE user_id = ?", (new_admin_id,))
        if not cursor.fetchone():
            await update.message.reply_text(
                "❌ That user hasn't started the bot yet. Ask them to send /start first."
            )
            return
        add_broadcast_admin(new_admin_id, added_by=user_id)
        context.user_data['state'] = None
        try:
            await context.bot.send_message(
                chat_id=new_admin_id,
                text=(
                    "🎉 *You've been promoted to Admin\\!*\n\n"
                    "🛡️ *Access:* Full Admin\n\n"
                    "Send /admin to open your panel\\."
                ),
                parse_mode="MarkdownV2"
            )
        except Exception:
            pass
        await reopen_admin_panel(update, context, f"✅ User `{new_admin_id}` is now a Broadcast Admin!")
        return

    # ===== BAN/UNBAN states =====
    if state == 'WAIT_BAN_USER_ID':
        if not is_main_admin(user_id):
            return
        if not update.message or not update.message.text:
            return
        parts = update.message.text.strip().split(maxsplit=1)
        try:
            target_id = int(parts[0])
        except (ValueError, IndexError):
            await update.message.reply_text("❌ Invalid format. Send a numeric User ID (optionally with a reason).")
            return
        reason = parts[1] if len(parts) > 1 else ""
        if target_id == ADMIN_ID:
            await update.message.reply_text("❌ You cannot ban the main admin!")
            return
        if is_any_admin(target_id):
            await update.message.reply_text("❌ Remove admin access before banning this user.")
            return
        cursor = get_db_conn().cursor()
        cursor.execute("SELECT full_name, username FROM users WHERE user_id = ?", (target_id,))
        urow = cursor.fetchone()
        if not urow:
            await update.message.reply_text("❌ User not found in database. They must have started the bot at least once.")
            return
        conn = get_db_conn()
        cursor = conn.cursor()
        cursor.execute("UPDATE users SET is_banned = 1, ban_reason = ? WHERE user_id = ?", (reason, target_id))
        conn.commit()
        await notify_user_banned(context, target_id, reason)
        context.user_data['state'] = None
        name_disp = escape_markdown(urow[0]) if urow[0] else "N/A"
        await reopen_admin_panel(
            update, context,
            f"✅ **User Banned!**\n\n🆔 **User ID:** `{target_id}`\n👤 **Name:** {name_disp}\n📝 **Reason:** {escape_markdown(reason) if reason else 'None'}"
        )
        return

    if state == 'WAIT_UNBAN_USER_ID':
        if not is_main_admin(user_id):
            return
        if not update.message or not update.message.text:
            return
        try:
            target_id = int(update.message.text.strip())
        except ValueError:
            await update.message.reply_text("❌ Invalid User ID. Send a numeric Telegram User ID.")
            return
        conn = get_db_conn()
        cursor = conn.cursor()
        cursor.execute("SELECT full_name, username, is_banned FROM users WHERE user_id = ?", (target_id,))
        urow = cursor.fetchone()
        if not urow:
            await update.message.reply_text("❌ User not found in database.")
            return
        if not urow[2]:
            await update.message.reply_text("ℹ️ This user is not banned.")
            context.user_data['state'] = None
            await reopen_admin_panel(update, context)
            return
        cursor.execute("UPDATE users SET is_banned = 0, ban_reason = '' WHERE user_id = ?", (target_id,))
        conn.commit()
        await notify_user_unbanned(context, target_id)
        context.user_data['state'] = None
        name_disp = escape_markdown(urow[0]) if urow[0] else "N/A"
        await reopen_admin_panel(
            update, context,
            f"✅ **User Unbanned!**\n\n🆔 **User ID:** `{target_id}`\n👤 **Name:** {name_disp}"
        )
        return

    if state == 'WAIT_BROADCAST_MSG':
        if not is_any_admin(user_id):
            return
        mode = context.user_data.get('broadcast_mode')
        if mode not in ('normal', 'inline'):
            context.user_data['state'] = 'WAIT_BROADCAST_MODE'
            await update.message.reply_text(
                "⚠️ Choose Normal or Inline from the Broadcast menu first.")
            return
        context.user_data['broadcast_source'] = (update.effective_chat.id, update.message.message_id)
        if mode == 'normal':
            context.user_data['broadcast_buttons'] = None
            await show_broadcast_confirmation(context, update.effective_chat.id)
        else:
            context.user_data['state'] = 'WAIT_BROADCAST_BUTTONS'
            await update.message.reply_text(
                "🔗 Send URL buttons, one per line:\n"
                "🛒 Shop Now | https://t.me/AllStoreShopBot?start=prod_62\n\n"
                "After this, choose each button's colour. Send /skip for no buttons.",
                reply_markup=InlineKeyboardMarkup([[button("❌ Cancel", "admin_broadcast_cancel")]])
            )
        return

    if state == 'WAIT_BROADCAST_BUTTONS':
        if not is_any_admin(user_id):
            return
        raw = (update.message.text or '').strip()
        pending = []
        if raw.lower() != '/skip':
            entities = update.message.entities or []
            for line in raw.splitlines():
                if not line.strip():
                    continue
                parts = [part.strip() for part in line.split('|')]
                if len(parts) != 2:
                    await update.message.reply_text("❌ Use: 🛒 Shop Now | https://t.me/examplebot")
                    return
                label, url = parts
                parsed = urlparse(url)
                if not label or len(label) > 64 or parsed.scheme not in ('https', 'http') or not parsed.netloc:
                    await update.message.reply_text("❌ Invalid button name or URL.")
                    return
                # Telegram exposes pasted premium emoji as CUSTOM_EMOJI entities.
                # Their IDs are extracted automatically, never requested from admin.
                emoji_id = None
                # Telegram inline buttons support one premium emoji as a button
                # icon, not arbitrary custom-emoji entities within button text.
                # Locate the exact UTF-16 span, including emoji at the END.
                line_start = raw.find(line)
                line_offset = len(raw[:line_start].encode('utf-16-le')) // 2
                label_start = line_offset + (len(line) - len(line.lstrip())).__int__()
                label_end = line_offset + len(parts[0].encode('utf-16-le')) // 2
                matches = [e for e in entities if e.type == 'custom_emoji'
                           and e.custom_emoji_id and
                           line_offset <= e.offset < label_end]
                if matches:
                    chosen = matches[0]
                    emoji_id = str(chosen.custom_emoji_id)
                    # Remove the fallback glyph only for the icon selected.
                    # All other characters and emojis remain untouched.
                    start = chosen.offset - line_offset
                    end = start + chosen.length
                    units = label.encode('utf-16-le')
                    if 0 <= start < end <= len(units) // 2:
                        label = (units[:start * 2] + units[end * 2:]).decode('utf-16-le').strip()
                pending.append({'label': label, 'url': url, 'emoji_id': emoji_id})
                if len(pending) > 20:
                    await update.message.reply_text("❌ Maximum 20 buttons.")
                    return
        if not pending:
            context.user_data['broadcast_buttons'] = None
            await show_broadcast_confirmation(context, update.effective_chat.id)
            return
        context.user_data['broadcast_pending'] = pending
        context.user_data['broadcast_style_index'] = 0
        context.user_data['state'] = 'WAIT_BROADCAST_STYLES'
        await update.message.reply_text(
            broadcast_style_prompt(pending, 0),
            reply_markup=broadcast_style_keyboard())
        return

    if state == 'WAIT_TICKET_MSG':
        ticket_id = context.user_data.get('open_ticket_id')
        context.user_data['state'] = None
        context.user_data['open_ticket_id'] = None
        if not ticket_id:
            await update.message.reply_text("❌ Ticket session expired. Please open a new ticket.")
            return
        with DB_LOCK:
            get_db_conn().execute('UPDATE tickets SET message_id=?, replied=0 WHERE ticket_id=?', (update.message.message_id, ticket_id))
            get_db_conn().commit()
        user_obj = update.effective_user
        full_name_old = escape_markdown(user_obj.full_name) if user_obj.full_name else "N/A"
        full_name_mdv2 = md_escape(user_obj.full_name) if user_obj.full_name else "N/A"
        uname_mdv2 = f"@{md_escape(user_obj.username)}" if user_obj.username else "N/A"
        e = custom_emoji
        header_text = (
            f"{e('5776375003280838798','🎫')} <b>NEW SUPPORT TICKET</b> {e('5776375003280838798','🎫')}\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{e('6247031650018927149','🆔')} Ticket ID: <code>{ticket_id}</code>\n"
            f"{e('5987802868734760945','👤')} Name: {html.escape(user_obj.full_name or 'N/A')}\n"
            f"{e('6008104758236156926','🏷️')} Username: @{html.escape(user_obj.username or 'N/A')}\n"
            f"{e('6247031650018927149','🆔')} User ID: <code>{user_id}</code>\n"
            "━━━━━━━━━━━━━━━━━━━━\n"
            f"{e('5879841310902324730','✍️')} <b>Message:</b>"
        )
        try:
            await context.bot.send_message(chat_id=ADMIN_ID, text=header_text, parse_mode="HTML")
            await context.bot.copy_message(chat_id=ADMIN_ID, from_chat_id=update.effective_chat.id, message_id=update.message.message_id)
            await context.bot.send_message(
                chat_id=ADMIN_ID,
                text=f"{custom_emoji('5443038326535759644','💬')} Tap below to reply to {html.escape(user_obj.full_name or 'User')} on Ticket <code>{ticket_id}</code>:",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([[button("💬 Reply to Ticket", f"ticket_reply_{ticket_id}")]])
            )
        except Exception as e:
            logging.exception("Failed to forward ticket %s to admin", ticket_id)
            await update.message.reply_text("⚠️ Ticket saved, but admin delivery failed. Please contact support or try again.")
            return
        await update.message.reply_text(
            f"{custom_emoji('5776375003280838798','✅')} <b>Ticket submitted!</b> {custom_emoji('5776375003280838798','✅')}\n\n"
            f"{custom_emoji('6247031650018927149','🆔')} <b>Ticket ID:</b> <code>{html.escape(str(ticket_id))}</code>\n\n"
            f"{custom_emoji('5879813604068298387','⏳')} Our admin will reply here soon. {custom_emoji('5884106131822875141','🙏')}",
            parse_mode="HTML"
        )
        return

    if state == 'WAIT_TICKET_REPLY':
        if not is_main_admin(user_id):
            return
        ticket_id = context.user_data.get('reply_ticket_id')
        target_user_id = context.user_data.get('reply_user_id')
        if not ticket_id or not target_user_id:
            await update.message.reply_text("❌ Reply session expired. Tap Reply to Ticket again.")
            return
        try:
            await context.bot.send_message(
                chat_id=int(target_user_id),
                text=(f'{custom_emoji("5775937998948404844", "💬")} <b>ADMIN REPLIED TO YOUR TICKET</b>\n'
                      '━━━━━━━━━━━━━━━━━━━━\n'
                      f'{custom_emoji("5123359615727174427", "🎫")} <b>Ticket ID:</b> <code>{html.escape(str(ticket_id))}</code>\n'
                      f'{custom_emoji("5985433648810171091", "👨‍💻")} <b>From: ALL STORE SUPPORT</b>\n'
                      '━━━━━━━━━━━━━━━━━━━━\n'
                      f'{custom_emoji("6008104758236156926", "📩")} <b>Admin Message:</b>'),
                parse_mode="HTML")
            await context.bot.copy_message(
                chat_id=int(target_user_id),
                from_chat_id=update.effective_chat.id,
                message_id=update.message.message_id
            )
        except Exception as exc:
            logging.exception("Ticket %s delivery failed", ticket_id)
            await update.message.reply_text(
                f"❌ Reply not delivered: {exc}\nRetry sending your reply, or tap Cancel."
            )
            return
        with DB_LOCK:
            get_db_conn().execute('UPDATE tickets SET replied=1, status=? WHERE ticket_id=?', ('answered', ticket_id))
            get_db_conn().commit()
        context.user_data.pop('reply_ticket_id', None)
        context.user_data.pop('reply_user_id', None)
        context.user_data['state'] = None
        await update.message.reply_text(
            f"✅ Reply delivered to user {target_user_id} for Ticket {ticket_id}."
        )
        return

    if state == 'WAIT_RESTORE_FILE':
        if not is_any_admin(user_id):
            return
        context.user_data['state'] = None
        doc = update.message.document if update.message else None
        if not doc or not (doc.file_name or "").lower().endswith(".zip"):
            await update.message.reply_text(
                "❌ This is not a valid backup `.zip` file. Please send only a file created with 💾 Backup.",
                parse_mode="Markdown"
            )
            return
        tmp_zip = None
        tmp_db = None
        try:
            tg_file = await doc.get_file()
            tmp_zip = f"/tmp/restore_{uuid.uuid4().hex}.zip"
            await tg_file.download_to_drive(tmp_zip)

            db_entry_name = None
            with zipfile.ZipFile(tmp_zip, "r") as zf:
                for name in zf.namelist():
                    if not name.startswith("/") and ".." not in Path(name).parts and name.lower().endswith(".db"):
                        db_entry_name = name
                        break
                if not db_entry_name:
                    await update.message.reply_text("❌ No `.db` file was found in this zip — it doesn't look like a backup file.")
                    return
                tmp_db = f"/tmp/restore_{uuid.uuid4().hex}.db"
                with zf.open(db_entry_name) as src, open(tmp_db, "wb") as dst:
                    shutil.copyfileobj(src, dst)

            # Validate before touching the live database, then restore via SQLite's
            # online backup API (safe with WAL and existing database connections).
            with sqlite3.connect(tmp_db) as source:
                if source.execute('PRAGMA integrity_check').fetchone()[0] != 'ok':
                    raise ValueError('Backup database integrity check failed')
                required = {'users', 'products', 'plans', 'settings'}
                present = {r[0] for r in source.execute("SELECT name FROM sqlite_master WHERE type='table'")}
                if not required.issubset(present):
                    raise ValueError('Invalid shop backup: required tables are missing')
                with DB_LOCK:
                    global _DB_CONN
                    if _DB_CONN is not None:
                        _DB_CONN.close()
                        _DB_CONN = None
                    with sqlite3.connect(DB_PATH, timeout=60) as destination:
                        source.backup(destination)
            init_db()
            set_setting('auto_backup_last_success', str(time.time()))
            schedule_automatic_backups(context.application)

            await update.message.reply_text(
                "✅ **Restore Complete!**\n\n"
                "Restore All successful: users, balances, orders, payments, "
                "products, plans, keys, tickets, coupons and settings restored.",
                parse_mode="Markdown"
            )
        except Exception as e:
            logging.error(f"Restore failed: {e}")
            await update.message.reply_text(f"❌ Restore failed: {e}")
        finally:
            for p in (tmp_zip, tmp_db):
                if p and os.path.exists(p):
                    try:
                        os.remove(p)
                    except Exception:
                        pass
        return

    if state == 'WAIT_PROD_APK_FILES':
        if not is_any_admin(user_id):
            return
        pid = context.user_data.get('apklinks_pid')
        confirm_kb = InlineKeyboardMarkup([
            [button("✅ Confirm & Continue", "apklinks_confirm")],
            [button("⏭️ Skip Files", "apklinks_skip_files")],
            [button("❌ Cancel", "admin_cancel_flow")]
        ])
        if not pid:
            context.user_data['state'] = None
            await update.message.reply_text("❌ Session expired, please try again.")
            return
        doc = update.message.document if update.message else None
        if not doc:
            await update.message.reply_text(
                "❌ Please send the APK as an actual file attachment (not text or a link), "
                "or tap ⏭️ Skip Files.",
                reply_markup=confirm_kb
            )
            return
        files_list = context.user_data.setdefault('temp_apk_files', [])
        file_name = doc.file_name or f"file_{len(files_list) + 1}.apk"
        files_list.append((doc.file_id, file_name))
        await update.message.reply_text(
            f"✅ Added: {file_name}\nTotal APK(s) so far: {len(files_list)}\n\n"
            f"➡️ Send more APK files, or tap ✅ Confirm / ⏭️ Skip Files when done.",
            reply_markup=confirm_kb
        )
        return

    if state == 'WAIT_PROD_APK_VIDEO':
        if not is_any_admin(user_id):
            return
        pid = context.user_data.get('apklinks_pid')
        skip_kb = InlineKeyboardMarkup([
            [button("⏭️ Skip Video", "apklinks_skip_video")],
            [button("❌ Cancel", "admin_cancel_flow")]
        ])
        if not pid:
            context.user_data['state'] = None
            await update.message.reply_text("❌ Session expired, please try again.")
            return
        vid = update.message.video if update.message else None
        doc = update.message.document if update.message else None
        file_id = None
        if vid:
            file_id = vid.file_id
        elif doc and (doc.mime_type or "").startswith("video/"):
            file_id = doc.file_id
        if not file_id:
            await update.message.reply_text(
                "❌ Please send the video as an actual video file attachment (not a link/text), "
                "or tap ⏭️ Skip Video.",
                reply_markup=skip_kb
            )
            return

        files = context.user_data.get('temp_apk_files', [])
        links = context.user_data.get('temp_apk_links', [])
        apk_files_str = "\n".join(f"{fid}|||{fname}" for fid, fname in files)
        apk_links_str = "\n".join(links)
        conn = get_db_conn()
        cursor = conn.cursor()
        cursor.execute(
            "UPDATE products SET apk_files = ?, apk_links = ?, apk_video = ? WHERE pid = ?",
            (apk_files_str, apk_links_str, file_id, pid)
        )
        conn.commit()
        context.user_data.pop('apklinks_pid', None)
        context.user_data.pop('temp_apk_files', None)
        context.user_data.pop('temp_apk_links', None)
        context.user_data.pop('temp_apk_video', None)
        context.user_data['state'] = None
        link_note = f" + {len(links)} Link(s)" if links else ""
        await reopen_admin_panel(update, context, f"✅ {len(files)} APK file(s){link_note} + Video saved!")
        return

    if state == 'WAIT_PROD_VIDEO_LINK':
        if not is_any_admin(user_id):
            return
        pid = context.user_data.get('prodvideo_pid')
        if not pid:
            context.user_data['state'] = None
            await update.message.reply_text("❌ Session expired, please try again.")
            return

        text_msg = ""
        if update.message and update.message.text:
            text_msg = update.message.text.strip()

        if text_msg.lower() == 'clear':
            conn = get_db_conn()
            cursor = conn.cursor()
            cursor.execute("UPDATE products SET demo_video = '' WHERE pid = ?", (pid,))
            conn.commit()
            context.user_data['state'] = None
            await reopen_admin_panel(update, context, "✅ Demo video removed!")
            return

        vid = update.message.video if update.message else None
        doc = update.message.document if update.message else None
        file_id = None
        if vid:
            file_id = vid.file_id
        elif doc and (doc.mime_type or "").startswith("video/"):
            file_id = doc.file_id

        if not file_id and text_msg:
            parsed = urlparse(text_msg)
            if parsed.scheme == "https" and parsed.hostname in ("t.me", "www.t.me") and parsed.path.strip("/"):
                file_id = text_msg
        if not file_id:
            await update.message.reply_text(
                "❌ Send a valid Telegram video post link (https://t.me/channel/123) or upload a video file.",
                reply_markup=cancel_button_keyboard()
            )
            return

        conn = get_db_conn()
        cursor = conn.cursor()
        cursor.execute("UPDATE products SET demo_video = ? WHERE pid = ?", (file_id, pid))
        conn.commit()
        context.user_data['state'] = None
        await reopen_admin_panel(update, context, "✅ Demo video updated!")
        return

    if state == 'WAIT_MANUAL_DEPOSIT_QR':
        if not is_main_admin(user_id):
            return
        if not update.message.photo:
            await update.message.reply_text("📷 Please upload the QR as a photo.")
            return
        set_setting('manual_deposit_qr', update.message.photo[-1].file_id)
        context.user_data['state'] = None
        await update.message.reply_text("✅ Manual deposit QR saved successfully.")
        return

    if state in ('WAIT_BINANCE_ID', 'WAIT_BINANCE_RATE', 'WAIT_BINANCE_CREDIT'):
        if not is_any_admin(user_id) or update.message is None:
            context.user_data['state'] = None
            return
        btext = (update.message.text or '').strip()
        if state == 'WAIT_BINANCE_ID':
            if btext.lower() in ('clear', 'remove', 'none'):
                set_setting('binance_id', '')
                await finish_payment_input(update, context, "✅ Binance ID removed.", delete_input=False)
                return
            if not (3 <= len(btext) <= 100) or any(ch.isspace() for ch in btext):
                await update.message.reply_text("❌ Invalid Binance ID (3-100 characters, no spaces). Send again:")
                return
            set_setting('binance_id', btext)
            await finish_payment_input(update, context, "✅ Binance ID saved!", delete_input=False)
            return
        if state == 'WAIT_BINANCE_RATE':
            try:
                rate_val = float(btext.replace('₹', '').replace(',', ''))
                if not _math.isfinite(rate_val) or not (0 < rate_val <= 100000):
                    raise ValueError
            except ValueError:
                await update.message.reply_text("❌ Invalid rate. Send a number, for example: 92.5")
                return
            set_setting('binance_rate', f"{rate_val:.4f}".rstrip('0').rstrip('.'))
            await finish_payment_input(update, context, f"✅ Binance rate saved: 1 USDT = ₹{rate_val:g}", delete_input=False)
            return
        await process_binance_credit(update, context)
        return

    if state == 'WAIT_BINANCE_AMOUNT':
        if update.message is None:
            return
        btext = (update.message.text or '').strip().lower().replace('usdt', '').replace(',', '').strip()
        try:
            bamt = float(btext)
            if not _math.isfinite(bamt) or not (1 <= bamt <= 100000):
                raise ValueError
        except ValueError:
            await update.message.reply_text(
                "❌ Invalid amount. Enter at least 1 USDT.\nExample: 5 or 12.5",
                reply_markup=InlineKeyboardMarkup([[button("Back", "deposit_binance", style="danger")]]))
            return
        if is_payment_maintenance() or not binance_available():
            context.user_data['state'] = None
            await update.message.reply_text("⚠️ Binance payment is not available right now. Please contact admin.")
            return
        b_text, b_markup = build_binance_payment_screen(context, round(bamt, 2), 'Wallet deposit')
        await update.message.reply_text(b_text, parse_mode='HTML', reply_markup=b_markup)
        return

    if state == 'WAIT_BINANCE_SCREENSHOT':
        await submit_binance_screenshot(update, context)
        return

    if state == 'WAIT_MANUAL_DEPOSIT_SCREENSHOT':
        if not update.message.photo:
            await update.message.reply_text("📸 Please upload your payment screenshot as a photo.")
            return
        amount = float(context.user_data.get('deposit_amount') or 0)
        if amount < 1:
            context.user_data['state'] = None
            await update.message.reply_text("❌ Deposit session expired. Please start Add Balance again.")
            return
        dep_id = "RF-" + uuid.uuid4().hex[:12].upper()
        photo_id = update.message.photo[-1].file_id
        user = update.effective_user
        manual_plan_id = context.user_data.get('manual_checkout_plan_id')
        manual_qty = max(1, min(20, int(context.user_data.get('manual_checkout_quantity', 1))))
        manual_discount = float(context.user_data.get('manual_checkout_discount', 0) or 0)
        manual_coupon = str(context.user_data.get('manual_checkout_coupon_code', '') or '')
        manual_purpose = str(context.user_data.get('manual_checkout_purpose', 'Wallet deposit') or 'Wallet deposit')
        get_db_conn().execute(
            "INSERT INTO manual_deposits(deposit_id,user_id,amount,status,screenshot_file_id,plan_id,purchase_quantity,purchase_discount,coupon_code,purpose) "
            "VALUES(?,?,?,'PENDING',?,?,?,?,?,?)",
            (dep_id, user_id, amount, photo_id, manual_plan_id, manual_qty, manual_discount, manual_coupon, manual_purpose))
        get_db_conn().commit()
        context.user_data['state'] = None
        for k in ('deposit_amount','manual_checkout_plan_id','manual_checkout_quantity','manual_checkout_discount','manual_checkout_coupon_code','manual_checkout_purpose'):
            context.user_data.pop(k, None)
        stamp = datetime.now(timezone(timedelta(hours=5, minutes=30))).strftime('%d-%m-%Y %I:%M:%S %p')
        user_name = html.escape(user.full_name or 'N/A')
        username = ('@' + html.escape(user.username)) if user.username else 'N/A'
        admin_caption = (
            f"{custom_emoji('5985433648810171091','🧾')} <b>NEW MANUAL DEPOSIT REQUEST</b>\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{custom_emoji('5985433648810171091','👤')} <b>Name:</b> {user_name}\n\n"
            f"{custom_emoji('5879501875341955281','🔗')} <b>Username:</b> {username}\n\n"
            f"{custom_emoji('6247031650018927149','🆔')} <b>User ID:</b> <code>{user_id}</code>\n\n"
            f"{custom_emoji('6030822047150512346','💵')} <b>Amount:</b> ₹{amount:.2f}\n\n"
            f"{custom_emoji('6030822047150512346','🛍️')} <b>Purpose:</b> {html.escape(manual_purpose)}\n\n"
            f"{custom_emoji('5807461353799030682','💼')} <b>Current Wallet:</b> ₹{wallet_inr(user_id):.2f}\n\n"
            f"{custom_emoji('5807461353799030682','🕒')} <b>Time:</b> {stamp} IST\n\n"
            f"{custom_emoji('6247031650018927149','🧾')} <b>Request:</b> <code>{dep_id}</code>\n"
            "━━━━━━━━━━━━━━━━━━━━\n\n"
            f"{custom_emoji('5985346521103604145','⚠️')} Verify the screenshot carefully before approving."
        )
        admin_kb = InlineKeyboardMarkup([
            [button("✅ Approve & Credit", f"manualdep_approve_{dep_id}", style="success")],
            [button("🔄 Recheck", f"manualdep_recheck_{dep_id}", style="primary"),
             button("❌ Reject", f"manualdep_reject_{dep_id}", style="danger")]
        ])
        try:
            await context.bot.send_photo(ADMIN_ID, photo=photo_id, caption=admin_caption,
                                         parse_mode='HTML', reply_markup=admin_kb)
            if manual_plan_id:
                en_status = "Your payment is pending admin verification. After approval, your product order will be processed automatically."
                hi_status = "आपका पेमेंट एडमिन वेरिफाई करेगा। अप्रूवल के बाद आपका प्रोडक्ट ऑर्डर अपने आप प्रोसेस होगा।"
            else:
                en_status = "Your payment is pending admin verification. Your wallet will be credited after approval."
                hi_status = "आपका पेमेंट एडमिन वेरिफाई करेगा। अप्रूवल के बाद वॉलेट में बैलेंस जुड़ जाएगा।"
            await update.message.reply_text(
                f"{custom_emoji('6181503089170719301','✅')} <b>SCREENSHOT SUBMITTED SUCCESSFULLY!</b>\n"
                "━━━━━━━━━━━━━━━━━━━━\n\n"
                f"{custom_emoji('5933624480520736900','🇬🇧')} <b>ENGLISH</b>\n\n"
                f"{en_status}\n\n"
                f"{custom_emoji('6145295789015964970','🇮🇳')} <b>हिंदी</b>\n\n"
                f"{hi_status}",
                parse_mode='HTML')
        except Exception:
            logging.exception("Manual deposit admin notification failed")
            await update.message.reply_text("⚠️ Screenshot was saved, but admin notification failed. Please contact support.")
        return

    if not update.message.text:
        return
    text = update.message.text.strip()

    if state == 'WAIT_DEPOSIT_AMT':
        try:
            amt = float(text)
            if not (1 <= amt <= 1000000):
                raise ValueError
        except ValueError:
            await update.message.reply_text("❌ Invalid amount. Enter INR amount of at least ₹1.")
            return
        context.user_data['state'] = None
        context.user_data['deposit_amount'] = round(amt, 2)
        await update.message.reply_text(
            f"💰 <b>DEPOSIT AMOUNT: ₹{amt:.2f}</b>\nChoose payment method:",
            parse_mode='HTML',
            reply_markup=InlineKeyboardMarkup([
                [button("🔵 Auto UPI Deposit", "deposit_method_auto", style="primary")],
                [button("🟢 Manual Deposit", "deposit_method_manual", style="success")]
            ]))
        return
        # Remove the amount-entry prompt so only the QR message remains visible.
        prompt_id = context.user_data.pop('deposit_prompt_message_id', None)
        if prompt_id:
            try:
                await context.bot.delete_message(chat_id=user_id, message_id=prompt_id)
            except Exception:
                logging.debug("Could not remove deposit prompt %s", prompt_id)
        inr_amount = round(amt, 2)
        if inr_amount < 1:
            await update.message.reply_text("❌ Minimum UPI QR amount is ₹1. Increase the INR amount.")
            return
        ok, info = await raise_payment_qr(context, user_id, inr_amount, 0.0, purpose="balance", label="INR Wallet Deposit")
        if not ok:
            if info == "PAYMENT_MAINTENANCE":
                await update.message.reply_text(PAYMENT_MAINTENANCE_MSG, parse_mode="MarkdownV2")
            elif info == "UPI_NOT_SET":
                await update.message.reply_text("❌ *UPI Not Set\\!*\n\nPlease contact admin\\.", parse_mode="MarkdownV2")
            else:
                await update.message.reply_text(
                    "❌ Payment QR could not be generated. Please try again later or contact support."
                )
        return

    if state == 'WAIT_PROFILE_COUPON_CODE':
        context.user_data['state'] = None
        code = text.strip().upper()
        ok, result = validate_coupon_for_user(code, user_id)
        if not ok:
            await update.message.reply_text(f"{custom_emoji('5985346521103604145','❌')} {html.escape(str(result).removeprefix('❌ '))}", parse_mode="HTML", reply_markup=InlineKeyboardMarkup([[back_button('user_profile')]]))
            return
        context.user_data['order_coupon'] = {'code': result[0], 'discount': float(result[1])}
        await update.message.reply_text(
            f"{custom_emoji('6181503089170719301','🎟️')} Coupon {html.escape(code)} activated: {float(result[1]):g}% OFF. Open Shop Now and checkout to use it.",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[button('Shop Now', 'user_shop', style='success')], [back_button('user_profile')]])
        )
        return

    if state == 'WAIT_ORDER_COUPON_CODE':
        context.user_data['state'] = None
        code = text.strip().upper()
        plan_id = context.user_data.get('order_plan_id')
        if not plan_id:
            await update.message.reply_text("❌ Session expired, please try again from /start.")
            return
        ok, result = validate_coupon_for_user(code, user_id)
        if not ok:
            if result == "❌ Invalid coupon code.":
                await update.message.reply_text(f"{custom_emoji('5985346521103604145','❌')} Invalid coupon code.", parse_mode="HTML")
            else:
                await update.message.reply_text(result)
            return
        _, discount, max_users, used_count, expires_at, source, owner_uid = result
        context.user_data['order_coupon'] = {'code': code, 'discount': discount}
        flow = context.user_data.get('order_flow', 'summary')
        back_cb = "confirm_back_purchase" if flow == 'confirm' else (f"qty_back_{context.user_data.get('order_plan_id')}" if flow == 'quantity' else "order_back_summary")
        keyboard = [[button(BTN_TEXT["btn_back"], back_cb)]]
        await update.message.reply_text(
            f"✅ Coupon `{code}` applied\\! \\-{fmt_amount(discount)}% discount added\\.",
            parse_mode="MarkdownV2", reply_markup=InlineKeyboardMarkup(keyboard)
        )
        return

    if not is_any_admin(user_id):
        return

    conn = get_db_conn()
    cursor = conn.cursor()

    if state == 'WAIT_SUPPORT_UNAME':
        s_uname = text.replace("@", "").strip()
        set_setting('support_username', s_uname)
        context.user_data['state'] = None
        await reopen_admin_panel(update, context, f"✅ Support username updated to `@{s_uname}`!")

    elif state == 'WAIT_PROD_NAMES_BULK':
        names = [n.strip() for n in text.split("\n") if n.strip()]
        if not names:
            await update.message.reply_text("❌ Send at least one product name, one name per line.", reply_markup=cancel_button_keyboard())
            return
        context.user_data['temp_prod_names'] = names
        context.user_data['state'] = 'WAIT_PROD_PIDS_BULK'
        preview = "\n".join(f"{i + 1}. {n}" for i, n in enumerate(names))
        await update.message.reply_text(
            f"✅ Received {len(names)} product name(s):\n{preview}\n\n"
            f"➡️ **Step 2/2:** Now send {len(names)} PID(s), one per line, in the same order as above:\n"
            f"*(Example:*\n`DRIP_NONROOT`\n`HG_NONROOT`\n`PRIME_NONROOT`*)*",
            parse_mode="Markdown",
            reply_markup=cancel_button_keyboard()
        )

    elif state == 'WAIT_PROD_PIDS_BULK':
        names = context.user_data.get('temp_prod_names', [])
        pids_raw = [p.strip() for p in text.split("\n") if p.strip()]
        if len(pids_raw) != len(names):
            await update.message.reply_text(
                f"❌ You sent {len(names)} product name(s) but {len(pids_raw)} PID(s). "
                f"The line count must match — send {len(names)} PID(s) again:",
                reply_markup=cancel_button_keyboard()
            )
            return
        normalized = [(name, pid_raw.strip().upper().replace(" ", "_")) for name, pid_raw in zip(names, pids_raw)]
        seen_pids = set()
        duplicate_input = []
        duplicate_existing = []
        for name, pid in normalized:
            if not pid:
                duplicate_input.append(pid or '(blank)')
            if pid in seen_pids:
                duplicate_input.append(pid)
            seen_pids.add(pid)
            if cursor.execute("SELECT 1 FROM products WHERE pid=? LIMIT 1", (pid,)).fetchone():
                duplicate_existing.append(pid)
        if duplicate_input or duplicate_existing:
            problems = []
            if duplicate_existing:
                problems.append("Already used PID(s): " + ", ".join(sorted(set(duplicate_existing))))
            if duplicate_input:
                problems.append("Duplicate/blank PID(s) in this submission: " + ", ".join(sorted(set(duplicate_input))))
            await update.message.reply_text(
                "❌ PRODUCT NOT SAVED\n\n" + "\n".join(problems) +
                "\n\nSend a corrected PID list. No products were changed.",
                reply_markup=cancel_button_keyboard()
            )
            return
        created = []
        cursor.execute("SELECT COALESCE(MAX(sort_order), -1) FROM products")
        max_order_row = cursor.fetchone()
        next_order = (max_order_row[0] if max_order_row and max_order_row[0] is not None else -1) + 1
        try:
            with DB_LOCK:
                for name, pid in normalized:
                    cursor.execute("INSERT INTO products (pid, name, sort_order) VALUES (?, ?, ?)", (pid, name, next_order))
                    next_order += 1
                    created.append((name, pid))
                conn.commit()
        except sqlite3.IntegrityError:
            conn.rollback()
            await update.message.reply_text(
                "❌ PID already exists. No product was saved. Please send a unique PID list.",
                reply_markup=cancel_button_keyboard()
            )
            return
        context.user_data.pop('temp_prod_names', None)
        context.user_data['state'] = None
        summary = "\n".join(f"• **{escape_markdown(n)}** — `{p}`" for n, p in created)
        await reopen_admin_panel(update, context, f"✅ {len(created)} Product(s) Added!\n\n{summary}\n\n➡️ Don't forget to add plans (Manage Product → Add Plan).")

    elif state == 'WAIT_PLAN_DURATIONS_BULK':
        durations = [d.strip() for d in text.split("\n") if d.strip()]
        if not durations:
            await update.message.reply_text("❌ Send at least one duration, one duration per line.", reply_markup=cancel_button_keyboard())
            return
        context.user_data['temp_plan_durations'] = durations
        context.user_data['state'] = 'WAIT_PLAN_PRICES_BULK'
        preview = "\n".join(f"{i + 1}. {d}" for i, d in enumerate(durations))
        await update.message.reply_text(
            f"✅ Received {len(durations)} duration(s):\n{preview}\n\n"
            f"➡️ **Step 2/4:** Now send {len(durations)} Normal Price(s) (₹), in the same order:\n"
            f"*(Example:*\n`9`\n`65`*)*",
            parse_mode="Markdown",
            reply_markup=cancel_button_keyboard()
        )

    elif state == 'WAIT_PLAN_PRICES_BULK':
        durations = context.user_data.get('temp_plan_durations', [])
        price_lines = [p.strip() for p in text.split("\n") if p.strip()]
        if len(price_lines) != len(durations):
            await update.message.reply_text(
                f"❌ {len(durations)} Normal Price(s) needed, but you sent {len(price_lines)}. Send again:",
                reply_markup=cancel_button_keyboard()
            )
            return
        try:
            prices = [float(p) for p in price_lines]
        except ValueError:
            await update.message.reply_text("❌ Send numbers only — one price per line.", reply_markup=cancel_button_keyboard())
            return
        context.user_data['temp_plan_prices'] = prices
        context.user_data['state'] = 'WAIT_PLAN_RESELLER_PRICES_BULK'
        preview = "\n".join(f"{i + 1}. {durations[i]} → ₹{prices[i]:.2f}" for i in range(len(durations)))
        await update.message.reply_text(
            f"✅ Normal Price(s) set:\n{preview}\n\n"
            f"➡️ **Step 3/4:** Now send {len(durations)} Reseller Price(s) (₹), in the same order:\n"
            f"*(Example:*\n`7`\n`55`*)*",
            parse_mode="Markdown",
            reply_markup=cancel_button_keyboard()
        )

    elif state == 'WAIT_PLAN_RESELLER_PRICES_BULK':
        pid = context.user_data.get('temp_pid')
        durations = context.user_data.get('temp_plan_durations', [])
        prices = context.user_data.get('temp_plan_prices', [])
        r_lines = [p.strip() for p in text.split("\n") if p.strip()]
        if not pid or len(r_lines) != len(durations):
            await update.message.reply_text(
                f"❌ {len(durations)} Reseller Price(s) needed, but you sent {len(r_lines)} (or the session expired). Send again:",
                reply_markup=cancel_button_keyboard()
            )
            return
        try:
            r_prices = [float(p) for p in r_lines]
        except ValueError:
            await update.message.reply_text("❌ Send numbers only — one price per line.", reply_markup=cancel_button_keyboard())
            return

        new_ids = []
        for i in range(len(durations)):
            cursor.execute(
                "INSERT INTO plans (product_pid, duration, remote_duration, price, reseller_price, variant_id) VALUES (?, ?, ?, ?, ?, '')",
                (pid, durations[i], context.user_data.get('temp_plan_remotes', durations)[i], prices[i], r_prices[i])
            )
            new_ids.append(cursor.lastrowid)
        conn.commit()
        summary = "\n".join(
            f"• {durations[i]} — Normal ₹{prices[i]:.2f} / Reseller ₹{r_prices[i]:.2f}"
            for i in range(len(durations))
        )
        for k in ('temp_pid', 'temp_plan_durations', 'temp_plan_remotes', 'temp_plan_prices', 'temp_plan_reseller_prices'):
            context.user_data.pop(k, None)
        context.user_data['state'] = None
        kb = [] if os.getenv("STORE_CHILD_BOT") else [[button(f"🔗 Set Variant ID — {durations[i]}", f"admin_pv_plan_{new_ids[i]}")] for i in range(len(new_ids))]
        kb.append([back_button("admin_back_panel")])
        await update.message.reply_text(
            f"✅ {len(durations)} Plan(s) Added!\n\n{summary}\n\n"
            + ("✅ Child bots use manual keys only." if os.getenv("STORE_CHILD_BOT") else "➡️ **Step 4/4:** Choose each plan's KPPANEL Product ID (or use Settings → API Management → Auto Fill):"),
            parse_mode="Markdown",
            reply_markup=InlineKeyboardMarkup(kb)
        )

    elif state == 'WAIT_EDIT_PLAN_DURATION_NAME':
        plan_id = context.user_data.get('editplan_id')
        cursor.execute("UPDATE plans SET duration = ? WHERE id = ?", (text, plan_id))
        conn.commit()
        context.user_data['state'] = None
        await reopen_admin_panel(update, context, "✅ Plan duration name updated!")

    elif state == 'WAIT_EDIT_PLAN_REMOTE_DUR':
        plan_id = context.user_data.get('editplan_id')
        cursor.execute("UPDATE plans SET remote_duration = ? WHERE id = ?", (text, plan_id))
        conn.commit()
        context.user_data['state'] = None
        await reopen_admin_panel(update, context, "✅ Plan remote duration updated!")

    elif state == 'WAIT_KEYS_INPUT':
        pid = context.user_data.get('key_pid')
        dur = context.user_data.get('key_dur')
        keys_list = [k.strip() for k in text.split("\n") if k.strip()]
        for k in keys_list:
            cursor.execute("INSERT INTO keys (product_pid, duration, key_value) VALUES (?, ?, ?)", (pid, dur, k))
        if keys_list:
            cursor.execute("""
                INSERT INTO manual_stock_alert_state(product_pid, duration, alerted, updated_at)
                VALUES (?, ?, 0, CURRENT_TIMESTAMP)
                ON CONFLICT(product_pid, duration)
                DO UPDATE SET alerted = 0, updated_at = CURRENT_TIMESTAMP
            """, (str(pid), str(dur)))
        conn.commit()
        context.user_data['state'] = None
        await reopen_admin_panel(update, context, f"✅ Added {len(keys_list)} keys successfully!")

    elif state in ('WAIT_UPI_ID', 'WAIT_PAYTM_UPI'):
        val = text.strip()
        if not re.fullmatch(r"[A-Za-z0-9.\-_]{2,64}@[A-Za-z0-9.\-_]{2,64}", val):
            await update.message.reply_text("❌ Invalid UPI ID. Format: name@bank  (example: yourname@fam). Send again:")
            return
        if state == 'WAIT_UPI_ID':
            set_setting('fampay_upi', val)
            await finish_payment_input(update, context, "✅ FamPay UPI ID updated!", delete_input=False)
        else:
            set_setting('paytm_upi', val)
            await finish_payment_input(update, context, "✅ Paytm Merchant UPI ID updated!", delete_input=False)

    elif state in ('WAIT_FAMPAY_KEY', 'WAIT_PAYTM_API_KEY', 'WAIT_PAYTM_MID', 'WAIT_PAYTM_MKEY'):
        val = text.strip()
        if not val or len(val) > 300 or any(ch.isspace() for ch in val):
            await update.message.reply_text("❌ Invalid value (no spaces, max 300 characters). Send again:")
            return
        mapping = {
            'WAIT_FAMPAY_KEY': ('fampay_api_key', "✅ FamPay API Key updated!"),
            'WAIT_PAYTM_API_KEY': ('paytm_gateway_api_key', "✅ Paytm API Key updated!"),
            'WAIT_PAYTM_MID': ('paytm_merchant_id', "✅ Paytm Merchant ID updated!"),
            'WAIT_PAYTM_MKEY': ('paytm_merchant_key', "✅ Paytm Merchant Key updated!"),
        }
        key_name, ok_msg = mapping[state]
        set_setting(key_name, val)
        await finish_payment_input(update, context, ok_msg, delete_input=True)

    elif state == 'WAIT_STORE_API_KEY':
        val = text.strip()
        if not val or len(val) > 500 or any(ch.isspace() for ch in val):
            await update.message.reply_text("❌ Invalid API key. Send the key again without spaces.")
            return
        set_setting('store_api_key', val)
        context.user_data['state'] = None
        try:
            await update.message.delete()
        except Exception:
            pass
        await reopen_admin_panel(update, context, "✅ KPPANEL API key saved securely in the database.")

    elif state == 'WAIT_AI_KEY_INPUT':
        new_key = text.strip()
        set_setting('ai_api_key', new_key)
        _AI_WORKING["model"] = None
        _AI_WORKING["auth"] = None
        context.user_data['state'] = None
        warn = ""
        if not (new_key.startswith("AIzaSy") or new_key.startswith("AQ.")):
            warn = "\n\n⚠️ Note: Gemini keys normally start with `AIzaSy` or `AQ.` — double-check this key if AI Support still errors."
        try:
            await update.message.delete()
        except Exception:
            pass
        await reopen_admin_panel(update, context, f"✅ AI API Key updated!{warn}")

    elif state == 'WAIT_PLAN_RESELLER_PRICE':
        try:
            r_price = float(text)
        except ValueError:
            await update.message.reply_text("❌ Invalid amount.")
            return
        plan_id = context.user_data.get('edit_plan_id')
        cursor.execute("SELECT products.name, plans.duration, plans.reseller_price FROM plans JOIN products ON plans.product_pid = products.pid WHERE plans.id = ?", (plan_id,))
        prow = cursor.fetchone()
        cursor.execute("UPDATE plans SET reseller_price = ? WHERE id = ?", (r_price, plan_id))
        conn.commit()
        context.user_data['state'] = None
        if prow:
            msg = (
                f"✅ Plan Reseller Price updated!\n\n"
                f"📦 **Product:** {escape_markdown(prow[0])}\n"
                f"⏱️ **Plan:** {escape_markdown(prow[1])}\n"
                f"💵 **Old price:** ₹{prow[2]:.2f}\n"
                f"👑 **New Reseller price:** ₹{r_price:.2f}"
            )
        else:
            msg = "✅ Plan Reseller Price updated!"
        await update.message.reply_text(msg.replace("**", ""), reply_markup=price_return_keyboard(plan_id, True))

    elif state == 'WAIT_RESELLER_UPGRADE_PRICE':
        try:
            price = float(text)
        except ValueError:
            await update.message.reply_text("❌ Invalid price.")
            return
        set_setting('reseller_upgrade_price', str(price))
        context.user_data['state'] = None
        await reopen_admin_panel(update, context, f"✅ Reseller Upgrade Price set to ₹{price:.2f}!")

    elif state == 'WAIT_ADD_RESELLER_ID':
        try:
            uid = int(text)
        except ValueError:
            await update.message.reply_text("❌ Invalid User ID.")
            return
        cursor.execute("UPDATE users SET is_reseller = 1 WHERE user_id = ?", (uid,))
        conn.commit()
        try:
            notif_keyboard = InlineKeyboardMarkup([[
                button(BTN_TEXT["btn_shop"], "user_shop")
            ]])
            await context.bot.send_message(
                chat_id=uid,
                text=build_manual_reseller_upgrade_text(),
                parse_mode="HTML",
                reply_markup=notif_keyboard
            )
        except Exception as e:
            logging.error(f"Failed to notify user {uid} of manual reseller upgrade: {e}")
        context.user_data['state'] = None
        await reopen_admin_panel(update, context, f"✅ User `{uid}` promoted to Reseller!")

    elif state == 'WAIT_REM_RESELLER_ID':
        try:
            uid = int(text)
        except ValueError:
            await update.message.reply_text("❌ Invalid User ID.")
            return
        cursor.execute("UPDATE users SET is_reseller = 0 WHERE user_id = ?", (uid,))
        conn.commit()
        try:
            await context.bot.send_message(
                chat_id=uid,
                text=build_manual_reseller_removed_text(),
                parse_mode="HTML"
            )
        except Exception as e:
            logging.error(f"Failed to notify user {uid} of manual reseller removal: {e}")
        context.user_data['state'] = None
        await reopen_admin_panel(update, context, f"✅ User `{uid}` demoted from Reseller!")

    elif state == 'WAIT_NEW_PLAN_PRICE':
        try:
            price = float(text)
        except ValueError:
            await update.message.reply_text("❌ Invalid price.")
            return
        plan_id = context.user_data.get('chg_plan_id')
        cursor.execute("SELECT products.name, plans.duration, plans.price FROM plans JOIN products ON plans.product_pid = products.pid WHERE plans.id = ?", (plan_id,))
        prow = cursor.fetchone()
        cursor.execute("UPDATE plans SET price = ? WHERE id = ?", (price, plan_id))
        conn.commit()
        context.user_data['state'] = None
        if prow:
            msg = (
                f"✅ Plan Normal Price updated!\n\n"
                f"📦 **Product:** {escape_markdown(prow[0])}\n"
                f"⏱️ **Plan:** {escape_markdown(prow[1])}\n"
                f"💵 **Old price:** ₹{prow[2]:.2f}\n"
                f"💲 **New Normal price:** ₹{price:.2f}"
            )
        else:
            msg = "✅ Plan Normal Price updated!"
        await reopen_admin_panel(update, context, msg)

    elif state == 'WAIT_NEW_PROD_NAME':
        pid = context.user_data.get('rename_pid')
        cursor.execute("UPDATE products SET name = ? WHERE pid = ?", (text, pid))
        conn.commit()
        context.user_data['state'] = None
        await reopen_admin_panel(update, context, "✅ Product renamed successfully!")

    elif state == 'WAIT_PLAN_VARIANT_ID':
        plan_id = context.user_data.get('pv_plan_id')
        if not plan_id:
            context.user_data['state'] = None
            await update.message.reply_text("❌ Session expired. Open Manage Product → Set Plan Variant ID again.")
            return
        value = text.strip().lstrip('#')
        if value.lower() == 'clear':
            value = ''
        elif not value.isdigit() or int(value) <= 0:
            await update.message.reply_text("❌ Send a positive numeric Variant ID (catalog #id), or `clear` to remove it.", parse_mode="Markdown", reply_markup=cancel_button_keyboard())
            return
        conflict = variant_id_conflict(plan_id, value)
        if conflict:
            await update.message.reply_text(
                f"❌ Variant ID #{value} is already assigned to {conflict[0]} ({conflict[1]}). Send a different ID.",
                reply_markup=cancel_button_keyboard())
            return
        cursor.execute("UPDATE plans SET variant_id = ? WHERE id = ?", (value, plan_id))
        conn.commit()
        context.user_data['state'] = None
        context.user_data.pop('pv_plan_id', None)
        await reopen_admin_panel(update, context, f"✅ Plan Variant ID {'set to #' + value if value else 'cleared'}.")

    elif state == 'WAIT_NEW_PROD_PID':
        old_pid = context.user_data.get('chgpid_old_pid')
        if not old_pid:
            context.user_data['state'] = None
            await update.message.reply_text("❌ Session expired, please try again.")
            return
        new_pid = text.strip().upper().replace(" ", "_")
        if not new_pid:
            await update.message.reply_text("❌ Invalid PID. Please send a valid PID.", reply_markup=cancel_button_keyboard())
            return
        if new_pid == old_pid:
            context.user_data['state'] = None
            context.user_data.pop('chgpid_old_pid', None)
            await reopen_admin_panel(update, context, "ℹ️ PID unchanged — it's already that value.")
            return
        cursor.execute("SELECT 1 FROM products WHERE pid = ?", (new_pid,))
        if cursor.fetchone():
            await update.message.reply_text(
                f"❌ PID `{new_pid}` is already used by another product. Send a different PID.",
                parse_mode="Markdown", reply_markup=cancel_button_keyboard()
            )
            return
        try:
            cursor.execute("UPDATE products SET pid = ? WHERE pid = ?", (new_pid, old_pid))
            cursor.execute("UPDATE plans SET product_pid = ? WHERE product_pid = ?", (new_pid, old_pid))
            cursor.execute("UPDATE keys SET product_pid = ? WHERE product_pid = ?", (new_pid, old_pid))
            cursor.execute("UPDATE product_offer_users SET pid = ? WHERE pid = ?", (new_pid, old_pid))
            conn.commit()
        except Exception as e:
            conn.rollback()
            context.user_data['state'] = None
            context.user_data.pop('chgpid_old_pid', None)
            await update.message.reply_text(f"❌ Failed to change PID: {e}")
            return
        context.user_data['state'] = None
        context.user_data.pop('chgpid_old_pid', None)
        await reopen_admin_panel(
            update, context,
            f"✅ PID changed!\n\n🆔 Old: `{old_pid}`\n🆔 New: `{new_pid}`\n\n"
            f"Plans & Key stock moved automatically. Update any saved deep link to use the new PID."
        )

    elif state == 'WAIT_PRODUCT_LINEUP_SEARCH':
        term = text.strip()
        if term.lower() == 'all':
            term = ''
        context.user_data['lineup_search'] = term
        context.user_data['state'] = None
        markup, total, page, pages = _product_lineup_keyboard(0, term)
        if not total:
            await update.message.reply_text(
                f'❌ No product found for: {term}\nSend another product name to search.',
                reply_markup=cancel_button_keyboard())
            context.user_data['state'] = 'WAIT_PRODUCT_LINEUP_SEARCH'
            return
        await update.message.reply_text(
            f'↕️ LINE UP PRODUCTS · {total} match(es)\nUse ⬆️ / ⬇️ beside a product to move it.',
            reply_markup=markup)

    elif state == 'WAIT_PRODUCT_LINEUP':
        cursor.execute("SELECT pid FROM products")
        all_pids = set(r[0] for r in cursor.fetchall())
        lines = [l.strip().upper() for l in text.split("\n") if l.strip()]
        given_pids = set(lines)
        if len(lines) != len(given_pids):
            await update.message.reply_text(
                "❌ Duplicate PID(s) found in your list. Send the full list again, one PID per line, no repeats.",
                reply_markup=cancel_button_keyboard()
            )
            return
        if given_pids != all_pids:
            missing = all_pids - given_pids
            extra = given_pids - all_pids
            err = "❌ PID list doesn't match your current products."
            if missing:
                err += f"\n\n⚠️ Missing: {', '.join(sorted(missing))}"
            if extra:
                err += f"\n\n⚠️ Unknown: {', '.join(sorted(extra))}"
            err += "\n\nSend the full corrected list again (every PID, one per line):"
            await update.message.reply_text(err, reply_markup=cancel_button_keyboard())
            return
        for i, pid in enumerate(lines):
            cursor.execute("UPDATE products SET sort_order = ? WHERE pid = ?", (i, pid))
        conn.commit()
        context.user_data['state'] = None
        cursor.execute("SELECT pid, name FROM products ORDER BY sort_order, name")
        new_order = cursor.fetchall()
        preview = "\n".join(f"{i + 1}. {escape_markdown(p[1])}" for i, p in enumerate(new_order))
        await reopen_admin_panel(update, context, f"✅ **Product Order Updated!**\n\n{preview}")

    elif state == 'WAIT_HOW_VIDEO_URL':
        if text.lower() == 'clear':
            set_setting('how_to_use_video', '')
            context.user_data['state'] = None
            await reopen_admin_panel(update, context, "✅ How-To-Use video removed!")
        else:
            set_setting('how_to_use_video', text)
            context.user_data['state'] = None
            await reopen_admin_panel(update, context, "✅ How-To-Use video URL updated!")

    elif state == 'WAIT_GROUP_LINK':
        pid = context.user_data.get('grplink_pid')
        if not pid:
            context.user_data['state'] = None
            context.user_data.pop('grplink_pid', None)
            await update.message.reply_text("❌ Session expired. Open Additional Features → Set Product Group Link and select the product again.")
            return

        group_link = text.strip()
        if group_link.lower() == 'clear':
            group_link = ''
        else:
            if group_link.startswith('t.me/') or group_link.startswith('telegram.me/'):
                group_link = 'https://' + group_link
            if not re.match(r'^https?://(t\.me|telegram\.me)/[^\s]+$', group_link, re.IGNORECASE):
                await update.message.reply_text(
                    "❌ Invalid Telegram group/channel link. Send a link like `https://t.me/+InviteCode` or `https://t.me/channelname`.\n"
                    "Send `clear` to remove this product's saved link.",
                    parse_mode="Markdown", reply_markup=cancel_button_keyboard()
                )
                return

        cursor.execute("UPDATE products SET group_link = ? WHERE pid = ?", (group_link, pid))
        conn.commit()
        context.user_data['state'] = None
        context.user_data.pop('grplink_pid', None)
        await reopen_admin_panel(update, context, "✅ Group/Updates link cleared!" if not group_link else "✅ Group/Updates link updated!")

    elif state == 'WAIT_ADD_BAL_INPUT':
        parts = text.split()
        try:
            if len(parts) != 2: raise ValueError
            uid, amt = int(parts[0]), float(parts[1])
            if uid <= 0 or not (0 < amt < 1000000) or not __import__('math').isfinite(amt):
                raise ValueError
        except ValueError:
            await update.message.reply_text('❌ Format: USER_ID INR_AMOUNT\nExample: 8932730901 30')
            return
        if not conn.execute('SELECT 1 FROM users WHERE user_id=?', (uid,)).fetchone():
            await update.message.reply_text('❌ User not found. No balance added.')
            return
        amount_label = parts[1]
        context.user_data['pending_balance_credit'] = (uid, amt / usdt_rate(), amount_label)  # internal legacy USDT units; input/output INR
        context.user_data['state'] = None
        preview = (
            f'{custom_emoji("5987583383021034169", "💰")} <b>CONFIRM BALANCE CREDIT</b>\n'
            '━━━━━━━━━━━━━━━━━━━━\n\n'
            f'{custom_emoji("6247031650018927149", "🆔")} User ID: <code>{uid}</code>\n'
            f'{custom_emoji("5974217466270716579", "💎")} Amount: <b>₹{amount_label}</b>\n'
            f'{custom_emoji("5879813604068298387", "💼")} Current Wallet: <b>₹{wallet_usdt(uid)*usdt_rate():.2f}</b>\n'
            f'{custom_emoji("5974217466270716579", "💎")} Wallet After Credit: <b>₹{wallet_usdt(uid)*usdt_rate() + amt:.2f}</b>\n\n'
            'Confirm to credit this wallet. Cancel makes no changes.'
        )
        await update.message.reply_text(preview, parse_mode='HTML', reply_markup=InlineKeyboardMarkup([
            [button('✅ Confirm Credit', 'admin_balance_confirm', style='success'),
             button('❌ Cancel', 'admin_balance_cancel', style='danger')]
        ]))
        return

    elif state == 'WAIT_REM_BAL_INPUT':
        parts = text.split()
        try:
            if len(parts) != 2:
                raise ValueError
            uid, amt_inr = int(parts[0]), float(parts[1])
            if uid <= 0 or not (0 < amt_inr < 1000000) or not __import__('math').isfinite(amt_inr):
                raise ValueError
        except ValueError:
            await update.message.reply_text("❌ Use: USER_ID INR_AMOUNT (example: 123456789 50)")
            return
        with DB_LOCK:
            conn = get_db_conn()
            try:
                conn.execute('BEGIN IMMEDIATE')
                row = conn.execute('SELECT COALESCE(usdt_balance,0), COALESCE(balance,0) FROM users WHERE user_id=?', (uid,)).fetchone()
                if row is None:
                    conn.rollback()
                    await update.message.reply_text('❌ User not found.')
                    return
                rate = usdt_rate()
                available = float(row[0]) * rate + float(row[1])
                if round(available, 2) < round(amt_inr, 2):
                    conn.rollback()
                    await update.message.reply_text(f'❌ Insufficient balance. Available: ₹{available:.2f}')
                    return
                # Deduct from INR legacy funds first, then USDT ledger equivalent.
                from_inr = min(max(float(row[1]), 0), amt_inr)
                from_usdt = min(max(float(row[0]), 0), max(0, amt_inr - from_inr) / rate)
                # Snap sub-paisa residue to zero when the displayed wallet is fully withdrawn.
                if round(available, 2) == round(amt_inr, 2):
                    conn.execute('UPDATE users SET balance=0, usdt_balance=0 WHERE user_id=?', (uid,))
                else:
                    conn.execute('UPDATE users SET balance=MAX(0,balance-?), usdt_balance=MAX(0,ROUND(usdt_balance-?,6)) WHERE user_id=?', (from_inr, from_usdt, uid))
                conn.commit()
                remaining = max(0.0, round(available - amt_inr, 2))
            except Exception:
                conn.rollback()
                raise
        context.user_data['state'] = None
        try:
            await context.bot.send_message(chat_id=uid, text=build_balance_removed_text(amt_inr, remaining), parse_mode='HTML')
        except Exception as exc:
            logging.warning('Balance removal notification failed for %s: %s', uid, exc)
        await reopen_admin_panel(update, context, f'✅ ₹{amt_inr:.2f} removed from user {uid}. New balance: ₹{remaining:.2f}')

    elif state == 'WAIT_PROD_APK_LINKS':
        new_links = [l.strip() for l in text.split("\n") if l.strip()]
        confirm_kb = InlineKeyboardMarkup([
            [button("✅ Confirm & Continue", "apklinks_confirm")],
            [button("⏭️ Skip Links", "apklinks_skip_links")],
            [button("❌ Cancel", "admin_cancel_flow")]
        ])
        if not new_links:
            await update.message.reply_text("❌ Send at least one link, or tap ⏭️ Skip Links.", reply_markup=confirm_kb)
            return
        links_list = context.user_data.setdefault('temp_apk_links', [])
        links_list.extend(new_links)
        await update.message.reply_text(
            f"✅ Added {len(new_links)} link(s). Total so far: {len(links_list)}\n\n"
            f"➡️ Send more links, or tap ✅ Confirm / ⏭️ Skip Links when done.",
            reply_markup=confirm_kb
        )

    elif state == 'WAIT_PRICING_USER_LOOKUP':
        raw_uid = text.strip()
        if not raw_uid.isdigit():
            await update.message.reply_text(
                "❌ Invalid User ID. Send numbers only, for example: 123456789",
                reply_markup=cancel_button_keyboard()
            )
            return
        target_uid = int(raw_uid)
        conn = get_db_conn()
        user_row = conn.execute(
            "SELECT full_name, username, is_reseller FROM users WHERE user_id=?", (target_uid,)
        ).fetchone()
        if not user_row:
            await update.message.reply_text(
                f"❌ User ID {target_uid} is not present in the bot's user database.",
                reply_markup=InlineKeyboardMarkup([[back_button('admin_menu_pricing', 'Pricing Management')]])
            )
            context.user_data['state'] = None
            return
        full_name, username, reseller_flag = user_row
        is_reseller_user = bool(reseller_flag)
        plan_rows = conn.execute(
            "SELECT p.id, x.name, p.duration, COALESCE(p.price,0), COALESCE(p.reseller_price,0), p.product_pid "
            "FROM plans p JOIN products x ON x.pid=p.product_pid ORDER BY x.name, p.id"
        ).fetchall()
        header = [
            "🔎 USER PRICING REPORT",
            "━━━━━━━━━━━━━━━━━━━━",
            f"Name: {full_name or 'N/A'}",
            f"Username: @{username}" if username else "Username: N/A",
            f"User ID: {target_uid}",
            f"Account Type: {'Reseller' if is_reseller_user else 'Normal User'}",
            f"Total Plans: {len(plan_rows)}",
            "━━━━━━━━━━━━━━━━━━━━",
            ""
        ]
        chunks=[]
        current='\n'.join(header)
        for plan_id, product_name, duration, normal_price, reseller_price, product_pid in plan_rows:
            try:
                actual = float(get_effective_price(target_uid, plan_id, normal_price, reseller_price, is_reseller_user, product_pid) or 0)
                custom = get_custom_price(target_uid, plan_id)
                line = (
                    f"📦 {product_name}\n"
                    f"⏱ Plan: {duration}\n"
                    f"👤 Normal: ₹{float(normal_price or 0):.2f} | Reseller: ₹{float(reseller_price or 0):.2f}\n"
                    f"💳 User Final Price: ₹{actual:.2f}"
                    + (" (Custom)" if custom is not None else "") + "\n"
                    "────────────────────\n"
                )
            except Exception:
                logging.exception('User pricing lookup failed for user=%s plan=%s', target_uid, plan_id)
                line = f"📦 {product_name} | {duration}\n❌ Price calculation failed for this plan.\n────────────────────\n"
            if len(current) + len(line) > 3500:
                chunks.append(current)
                current = "🔎 USER PRICING REPORT (CONTINUED)\n━━━━━━━━━━━━━━━━━━━━\n\n"
            current += line
        if current.strip():
            chunks.append(current)
        if not plan_rows:
            chunks=["🔎 USER PRICING REPORT\n━━━━━━━━━━━━━━━━━━━━\nNo products or plans are currently configured."]
        for i, chunk in enumerate(chunks):
            markup = InlineKeyboardMarkup([[back_button('admin_menu_pricing', 'Pricing Management')]]) if i == len(chunks)-1 else None
            await update.message.reply_text(chunk, reply_markup=markup)
        context.user_data['state'] = None

    elif state == 'WAIT_CUSTOM_PRICE_INPUT':
        parts = text.split()
        if len(parts) != 2:
            await update.message.reply_text("❌ Invalid format. Use: `<user_id> <price>`", parse_mode="Markdown")
            return
        try:
            uid = int(parts[0])
            price = float(parts[1])
        except ValueError:
            await update.message.reply_text("❌ Invalid User ID or Price.")
            return
        plan_id = context.user_data.get('custprice_plan_id')
        cursor.execute("INSERT OR REPLACE INTO custom_prices (user_id, plan_id, price) VALUES (?, ?, ?)", (uid, plan_id, price))
        conn.commit()
        context.user_data['state'] = None
        await reopen_admin_panel(update, context, f"✅ Custom price ₹{price:.2f} set for user `{uid}`!")

    elif state == 'WAIT_CHECK_BAL_ID':
        try:
            uid = int(text)
        except ValueError:
            await update.message.reply_text("❌ Invalid User ID.")
            return
        cursor.execute("SELECT full_name, username, is_reseller FROM users WHERE user_id=?", (uid,))
        row = cursor.fetchone()
        context.user_data['state'] = None
        if not row:
            await update.message.reply_text("❌ User not found.")
        else:
            balance = wallet_inr(uid)
            stats = conn.execute("SELECT COUNT(*), COALESCE(SUM(price),0) FROM history WHERE user_id=?", (uid,)).fetchone()
            orders, spent = int(stats[0]), float(stats[1])
            name = html.escape(str(row[0] or 'N/A'))
            uname = html.escape('@'+str(row[1])) if row[1] else 'N/A'
            account = 'Reseller' if row[2] else 'User'
            await update.message.reply_text(
                f"{custom_emoji('5231012545799666522','🔍')} <b>USER BALANCE INFO</b>\n━━━━━━━━━━━━━━━━━━━━\n\n"
                f"{custom_emoji('5316992572680320646','👤')} Name: {name}\n"
                f"{custom_emoji('6028435952299413210','🏷')} Username: {uname}\n"
                f"🆔 User ID: <code>{uid}</code>\n"
                           f"💎 Account Type: {html.escape(account)}\n"
                f"{custom_emoji('5974217466270716579','💼')} Balance: <b>₹{balance:.2f}</b>\n"
                f"{custom_emoji('5994502837327892086','📥')} Today Deposit: <b>₹{today_deposit_inr(uid):.2f}</b>\n"
                f"{custom_emoji('5985433648810171091','📦')} Total Orders: <b>{orders}</b>\n"
                f"{custom_emoji('5994352358853709217','💎')} Total Spend: <b>₹{spent:.2f}</b>\n"
                f"{custom_emoji('6028435952299413210','🏷')} Account: <b>{account}</b>", parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton(text="Copy User ID", api_kwargs={"copy_text": {"text": str(uid)}})], [button("📦 View All Orders & Keys", f"admin_user_orders_{uid}_0")]]))

    elif state == 'WAIT_COUPON_PERCENT':
        try:
            pct = float(text)
            if pct <= 0 or pct > 100:
                raise ValueError
        except ValueError:
            await update.message.reply_text("❌ Invalid %. Send a number between 1 and 100.")
            return
        context.user_data['temp_coupon_pct'] = pct
        context.user_data['state'] = 'WAIT_COUPON_MAX_USERS'
        await update.message.reply_text(
            "➡️ **Step 2/4:** How many users can use this coupon?\n*(Example: `10` or `20`)*",
            parse_mode="Markdown", reply_markup=cancel_button_keyboard()
        )

    elif state == 'WAIT_COUPON_MAX_USERS':
        try:
            max_u = int(text)
            if max_u <= 0:
                raise ValueError
        except ValueError:
            await update.message.reply_text("❌ Invalid number.")
            return
        context.user_data['temp_coupon_maxu'] = max_u
        context.user_data['state'] = 'WAIT_COUPON_VALIDITY'
        await update.message.reply_text(
            "➡️ **Step 3/4:** How long should the coupon stay valid?\n*(Example: `24 hours` or `3 days`)*",
            parse_mode="Markdown", reply_markup=cancel_button_keyboard()
        )

    elif state == 'WAIT_COUPON_VALIDITY':
        hours = parse_duration_hours(text)
        if hours == float('inf') or hours <= 0:
            await update.message.reply_text("❌ Couldn't understand the format. Example: `24 hours` or `3 days`.", parse_mode="Markdown")
            return
        context.user_data['temp_coupon_hours'] = hours
        context.user_data['state'] = 'WAIT_COUPON_CUSTOM_CODE'
        await update.message.reply_text(
            "🏷️ **COUPON NAME — Step 4/4**\n\n"
            "Send a custom coupon name (example: `WELCOME15`) or send `RANDOM` for an auto-generated code.",
            parse_mode="Markdown", reply_markup=cancel_button_keyboard()
        )

    elif state == 'WAIT_COUPON_CUSTOM_CODE':
        raw_code = text.strip().upper()
        custom_code = None if raw_code in ('RANDOM', 'AUTO', 'SKIP') else raw_code
        pct = context.user_data.pop('temp_coupon_pct', None)
        max_u = context.user_data.pop('temp_coupon_maxu', None)
        hours = context.user_data.pop('temp_coupon_hours', None)
        context.user_data['state'] = None
        if pct is None or max_u is None or hours is None:
            await update.message.reply_text("❌ Session expired, please create the coupon again.")
            return
        try:
            code, expires_at = create_coupon(pct, max_u, hours, source='admin', code=custom_code)
        except ValueError as exc:
            context.user_data['state'] = 'WAIT_COUPON_CUSTOM_CODE'
            context.user_data['temp_coupon_pct'] = pct
            context.user_data['temp_coupon_maxu'] = max_u
            context.user_data['temp_coupon_hours'] = hours
            await update.message.reply_text(f"❌ {html.escape(str(exc))}\nSend another name or `RANDOM`.", parse_mode="HTML")
            return
        preview = (
            f"🎟️ <b>COUPON CREATED — PREVIEW</b>\n━━━━━━━━━━━━━━━━━━━━\n"
            f"🏷️ Code: <code>{html.escape(code)}</code>\n"
            f"💸 Discount: <b>{pct:g}% OFF</b>\n"
            f"👥 Usage limit: <b>{max_u}</b> users\n"
            f"⏳ Valid until: <b>{html.escape(to_ist_str(expires_at))} IST</b>\n"
            f"📌 Status: <b>ACTIVE</b>"
        )
        await update.message.reply_text(preview, parse_mode="HTML", reply_markup=InlineKeyboardMarkup([
            [button("📋 View Coupon", f"admin_coupon_preview_{code}")],
            [button("🎟️ Coupon Management", "admin_menu_coupon")]
        ]))

    elif state == 'WAIT_SPIN_BAL_RANGE':
        parts = text.split()
        if len(parts) != 2:
            await update.message.reply_text("❌ Format: `<min> <max>`", parse_mode="Markdown")
            return
        try:
            lo, hi = float(parts[0]), float(parts[1])
            if lo <= 0 or hi <= lo:
                raise ValueError
        except ValueError:
            await update.message.reply_text("❌ Invalid range.")
            return
        set_spin_setting('spin_balance_min', str(lo))
        set_spin_setting('spin_balance_max', str(hi))
        context.user_data['state'] = None
        await reopen_admin_panel(update, context, f"✅ Spin balance range set: ₹{lo} – ₹{hi}")

    elif state == 'WAIT_SPIN_COUPON_RANGE':
        parts = text.split()
        if len(parts) != 2:
            await update.message.reply_text("❌ Format: `<min> <max>`", parse_mode="Markdown")
            return
        try:
            lo, hi = float(parts[0]), float(parts[1])
            if lo <= 0 or hi <= lo or hi > 100:
                raise ValueError
        except ValueError:
            await update.message.reply_text("❌ Invalid range.")
            return
        set_spin_setting('spin_coupon_min', str(lo))
        set_spin_setting('spin_coupon_max', str(hi))
        context.user_data['state'] = None
        await reopen_admin_panel(update, context, f"✅ Spin coupon % range set: {lo}% – {hi}%")

    elif state == 'WAIT_SPIN_CHANCE':
        parts = text.split()
        if len(parts) != 2:
            await update.message.reply_text("❌ Format: `<coupon%> <balance%>`  (Example: `2 1`)", parse_mode="Markdown")
            return
        try:
            c_chance, b_chance = float(parts[0]), float(parts[1])
            if c_chance < 0 or b_chance < 0 or c_chance + b_chance > 100:
                raise ValueError
        except ValueError:
            await update.message.reply_text("❌ Both numbers must be between 0 and 100, and their total must not exceed 100.")
            return
        set_spin_setting('spin_coupon_chance', str(c_chance))
        set_spin_setting('spin_balance_chance', str(b_chance))
        context.user_data['state'] = None
        better = round(100 - c_chance - b_chance, 2)
        await reopen_admin_panel(
            update, context,
            f"✅ Spin odds set:\n🎫 Coupon {c_chance}%\n💰 Balance {b_chance}%\n😅 Better Luck Next Time {better}%"
        )

    elif state == 'WAIT_GLOBAL_OFFER_PERCENT':
        try:
            pct = float(text)
            if pct < 0 or pct > 100:
                raise ValueError
        except ValueError:
            await update.message.reply_text("❌ Invalid percentage. Send a number between 0 and 100 (0 disables the offer).")
            return
        set_global_offer_percent(pct)
        context.user_data['state'] = None
        if pct > 0:
            await reopen_admin_panel(
                update, context,
                f"✅ **All Users Offer set to {pct}% OFF!**\n\nEvery user now sees this discount on every product's price."
            )
        else:
            await reopen_admin_panel(update, context, "✅ All Users Offer disabled. Normal pricing restored for everyone.")

    # ===== PRODUCT OFFER: step 1 — discount % =====
    elif state == 'WAIT_PRODUCT_OFFER_PERCENT':
        pid = context.user_data.get('prodoffer_pid')
        target = context.user_data.get('prodoffer_target')
        if not pid or target not in OFFER_TARGET_LABELS:
            context.user_data['state'] = None
            await update.message.reply_text("❌ Session expired, please open Product Offer again.")
            return
        try:
            pct = float(text.replace("%", "").strip())
            if pct <= 0 or pct > 100:
                raise ValueError
        except ValueError:
            await update.message.reply_text(
                "❌ Invalid percentage. Send a number between 1 and 100 (Example: `5` or `10`).",
                parse_mode="Markdown", reply_markup=cancel_button_keyboard()
            )
            return

        if target == "custom":
            context.user_data['prodoffer_pct'] = pct
            context.user_data['state'] = 'WAIT_PRODUCT_OFFER_USERS'
            await update.message.reply_text(
                f"✅ Discount set: **{fmt_pct(pct)}%**\n\n"
                f"➡️ Now send the **User ID(s)** who should get this offer — one per line "
                f"or separated by spaces:\n*(Example:*\n`123456789`\n`987654321`*)*",
                parse_mode="Markdown",
                reply_markup=cancel_button_keyboard()
            )
            return

        save_product_offer(pid, pct, target)
        cursor.execute("SELECT name FROM products WHERE pid = ?", (pid,))
        prow = cursor.fetchone()
        pname = escape_markdown(prow[0]) if prow else escape_markdown(pid)
        for k in ('prodoffer_pid', 'prodoffer_target', 'prodoffer_pct'):
            context.user_data.pop(k, None)
        context.user_data['state'] = None
        await reopen_admin_panel(
            update, context,
            f"✅ **Product Offer Set!**\n\n"
            f"📦 **Product:** {pname}\n"
            f"💯 **Discount:** {fmt_pct(pct)}% OFF\n"
            f"👥 **For:** {OFFER_TARGET_LABELS[target]}"
        )

    # ===== PRODUCT OFFER: step 2 (custom users only) — user IDs =====
    elif state == 'WAIT_PRODUCT_OFFER_USERS':
        pid = context.user_data.get('prodoffer_pid')
        pct = context.user_data.get('prodoffer_pct')
        if not pid or not pct:
            context.user_data['state'] = None
            await update.message.reply_text("❌ Session expired, please open Product Offer again.")
            return
        ids = []
        for tok in re.findall(r"\d+", text):
            val = int(tok)
            if val not in ids:
                ids.append(val)
        if not ids:
            await update.message.reply_text(
                "❌ No valid User ID found. Send numeric User ID(s), one per line.",
                reply_markup=cancel_button_keyboard()
            )
            return
        save_product_offer(pid, pct, "custom", ids)
        cursor.execute("SELECT name FROM products WHERE pid = ?", (pid,))
        prow = cursor.fetchone()
        pname = escape_markdown(prow[0]) if prow else escape_markdown(pid)
        shown = ", ".join(f"`{u}`" for u in ids[:30])
        more = f" …+{len(ids) - 30} more" if len(ids) > 30 else ""
        for k in ('prodoffer_pid', 'prodoffer_target', 'prodoffer_pct'):
            context.user_data.pop(k, None)
        context.user_data['state'] = None
        await reopen_admin_panel(
            update, context,
            f"✅ **Product Offer Set!**\n\n"
            f"📦 **Product:** {pname}\n"
            f"💯 **Discount:** {fmt_pct(pct)}% OFF\n"
            f"👥 **For:** {OFFER_TARGET_LABELS['custom']} ({len(ids)})\n"
            f"🆔 {shown}{more}"
        )

    elif state == 'WAIT_AI_SUPPORT_QUESTION':
        if user_id == ADMIN_ID:
            try:
                parsed = parse_ai_price_command(text)
                if parsed:
                    product, duration, normal, reseller = parsed
                    row = find_ai_price_plan(product, duration)
                    context.user_data['ai_pending_price'] = (row[0], normal, reseller)
                    await update.message.reply_text(
                        f'💎 Confirm USDT Price Update\n\n📦 Product: {row[1]}\n⏱ Plan: {row[2]}\n\nNormal: {row[3]:g} → {normal:g} USDT\nReseller: {row[4]:g} → {reseller:g} USDT\n\nSave these prices?',
                        reply_markup=InlineKeyboardMarkup([[button('✅ Save Prices', 'admin_ai_price_save'), button('❌ Cancel', 'admin_ai_price_cancel')]])
                    )
                    return
            except ValueError as exc:
                await update.message.reply_text(f'❌ {exc}')
                return
        back_kb = InlineKeyboardMarkup([[back_button("admin_back_panel")]])

        if not get_ai_api_key():
            q = text.lower()
            keyword_map = {
                'prodoffer': ['product offer', 'offer on product', 'single product offer', 'one product offer', 'product discount'],
                'getnum': ['get all num', 'all num', 'phone number', 'numbers', 'verified user'],
                'product': ['product', 'plan', 'pid', 'name'],
                'keys': ['key', 'stock'],
                'pricing': ['price', 'custom'],
                'reseller': ['reseller'],
                'payment': ['payment', 'upi', 'fampay', 'paytm', 'qr'],
                'settings': ['api', 'setting', 'support link', 'video'],
                'extra': ['maintenance', 'toggle', 'stat'],
                'apks': ['apk', 'download link', 'download links'],
                'additional': ['deep link', 'description', 'demo'],
                'balance': ['balance', 'wallet'],
                'coupons': ['coupon', 'spin', 'discount'],
                'backup': ['backup', 'restore'],
                'payments_report': ['payment received', 'check all payment', 'all payments', 'today payment', "today's payment"],
                'pid': ['change pid', 'pid change', 'rename pid'],
                'lineup': ['line up', 'lineup', 'reorder', 'order products', 'product order'],
                'offer': ['all users offer', 'global offer', 'sitewide offer', 'offer for all', 'all user offer'],
                'adminmgmt': ['admin management', 'add admin', 'remove admin', 'broadcast admin', 'check admins'],
                'ban': ['ban', 'unban', 'banned', 'ban list', 'ban management'],
                'variant': ['variant', 'variant id'],
            }
            topic = next((t for t, kws in keyword_map.items() if any(k in q for k in kws)), None)
            answer = AI_HELP_TEXTS.get(
                topic,
                "❓ Please be more specific — product / keys / pricing / reseller / payment / settings / apks / coupons / balance / backup / pid / lineup / offer / product offer / admin management / ban management / variant id."
            )
            try:
                await update.message.reply_text(answer, parse_mode="Markdown", reply_markup=back_kb)
            except Exception:
                await update.message.reply_text(answer.replace("*", "").replace("`", ""), reply_markup=back_kb)
            return

        try:
            await context.bot.send_chat_action(chat_id=update.effective_chat.id, action="typing")
        except Exception:
            pass

        history = context.user_data.setdefault('ai_history', [])
        history.append({"role": "user", "content": text})
        ok, reply = await ask_ai(history)
        if ok:
            history.append({"role": "assistant", "content": reply})
            if len(history) > 20:
                del history[:len(history) - 20]
            await send_long_text(update.message, reply, reply_markup=back_kb)
        else:
            history.pop()
            await update.message.reply_text(
                f"❌ AI error: {reply}\n\n"
                f"👉 Fix: ⚙️ Settings → 🤖 Set AI API Key → paste a fresh Gemini key "
                f"(from aistudio.google.com/apikey).",
                reply_markup=back_kb
            )


# ============================================================
# GLOBAL ERROR HANDLER
# ============================================================
async def global_error_handler(update: object, context: ContextTypes.DEFAULT_TYPE):
    logging.error("Unhandled bot exception", exc_info=(type(context.error), context.error, context.error.__traceback__) if context.error else None)
    # Never spam users with a generic error during checkout: the traceback is
    # logged for debugging, and purchase handlers manage their own recovery.
    if isinstance(update, Update) and update.callback_query:
        try:
            await update.callback_query.answer("Request failed. Please retry.", show_alert=True)
        except Exception:
            pass



# ============================================================
# KPPANEL API MANAGEMENT
# ============================================================
import json as _api_json

def load_api_providers():
    return {"KPPANEL": {"endpoint": API_URL + "/generate", "key": get_store_api_key()}}

def api_routes():
    return {}

async def generic_api_callback(update, context):
    q = update.callback_query
    data = q.data
    if not is_main_admin(q.from_user.id) or IS_CHILD_BOT:
        return
    try:
        await q.answer()
    except Exception:
        pass
    if data in ("admin_set_store_api", "admin_input_store_api"):
        context.user_data["state"] = "WAIT_STORE_API_KEY"
        await q.edit_message_text(
            "🔐 SET KPPANEL API KEY\n━━━━━━━━━━━━━━━━━━━━\n\n"
            f"Current key: {mask_secret(get_store_api_key())}\n\n"
            "Send your KPPANEL API key. It will be stored privately in the bot database.",
            reply_markup=cancel_button_keyboard())
        return
    if data in ("admin_api_balances_live", "admin_api_balance"):
        await q.edit_message_text(
            "KPPANEL API\n━━━━━━━━━━━━━━━━━━━━\n"
            f"Endpoint: {API_URL}/generate\n"
            f"API Key: {mask_secret(get_store_api_key())}\n\n"
            "The supplied API documentation provides the /generate endpoint only; balance/catalog checks are not enabled.",
            reply_markup=InlineKeyboardMarkup([[button("🔐 Change API Key", "admin_set_store_api")], [back_button("admin_menu_settings")]]))
        return
    lines = ["⚡ KPPANEL API MANAGEMENT", "━━━━━━━━━━━━━━━━━━━━",
             "Endpoint: " + API_URL + "/generate",
             "API Key: " + mask_secret(get_store_api_key()),
             "Status: " + ("Configured" if get_store_api_key() else "Not configured"),
             "", "Plan Variant ID = KPPANEL product_id."]
    rows = [[button("🔐 Set / Change API Key", "admin_set_store_api")],
            [button("🧩 Set Plan Product ID", "admin_plan_variant")],
            [back_button("admin_menu_settings")]]
    await safe_edit_message_text(q, "\n".join(lines), reply_markup=InlineKeyboardMarkup(rows))

async def generic_api_text(update, context, state):
    context.user_data["state"] = None


# ============================================================
# MONTHLY TOP BUYER REWARD (IST) — idempotent, restart-safe
# ============================================================
def top_buyers_month_window(now=None):
    now = now or datetime.now(timezone(timedelta(hours=5, minutes=30)))
    first = now.replace(day=1, hour=0, minute=0, second=0, microsecond=0)
    following = (first.replace(year=first.year + 1, month=1) if first.month == 12
                 else first.replace(month=first.month + 1))
    return first.strftime('%Y-%m-%d %H:%M:%S'), following.strftime('%Y-%m-%d %H:%M:%S'), first.strftime('%B %Y')


def _previous_month_window():
    ist = timezone(timedelta(hours=5, minutes=30))
    current = datetime.now(ist).replace(day=1, hour=0, minute=0, second=0, microsecond=0)
    previous = current - timedelta(days=1)
    previous = previous.replace(day=1, hour=0, minute=0, second=0, microsecond=0)
    return previous.strftime('%Y-%m-%d %H:%M:%S'), current.strftime('%Y-%m-%d %H:%M:%S'), previous.strftime('%Y-%m')


def settle_monthly_top_buyer():
    """Credit ₹10 once for the last finished IST month; return unsent notices."""
    start, end, month = _previous_month_window()
    with DB_LOCK:
        conn = get_db_conn()
        conn.execute("""CREATE TABLE IF NOT EXISTS top_buyer_rewards (
            month TEXT PRIMARY KEY, user_id INTEGER NOT NULL,
            username TEXT, full_name TEXT, total_spend REAL NOT NULL,
            total_orders INTEGER NOT NULL, before_balance REAL NOT NULL,
            after_balance REAL NOT NULL, reward_inr REAL NOT NULL, account_type TEXT NOT NULL DEFAULT 'User',
            notified INTEGER NOT NULL DEFAULT 0,
            created_at TEXT DEFAULT CURRENT_TIMESTAMP)""")
        try:
            conn.execute("ALTER TABLE top_buyer_rewards ADD COLUMN account_type TEXT NOT NULL DEFAULT 'User'")
        except sqlite3.OperationalError:
            pass
        conn.commit()
        try:
            conn.execute('BEGIN IMMEDIATE')
            exists = conn.execute('SELECT 1 FROM top_buyer_rewards WHERE month=?', (month,)).fetchone()
            if not exists:
                winner = conn.execute("""
                    SELECT h.user_id, COALESCE(u.username,''), COALESCE(u.full_name,''), COALESCE(u.is_reseller,0),
                           COUNT(*), COALESCE(SUM(h.price),0)
                    FROM history h JOIN users u ON u.user_id=h.user_id
                    WHERE datetime(h.date, '+330 minutes') >= ?
                      AND datetime(h.date, '+330 minutes') < ?
                      AND h.user_id != ? AND h.user_id NOT IN (SELECT user_id FROM admins)
                    GROUP BY h.user_id
                    ORDER BY SUM(h.price) DESC, COUNT(*) DESC, h.user_id ASC LIMIT 1
                """, (start, end, ADMIN_ID)).fetchone()
                if winner:
                    uid, username, full_name, is_reseller, orders, spent = winner
                    row = conn.execute('SELECT COALESCE(usdt_balance,0), COALESCE(balance,0) FROM users WHERE user_id=?', (uid,)).fetchone()
                    rate = usdt_rate()
                    before = round(float(row[0]) * rate + float(row[1]), 2)
                    # The existing wallet ledger is USDT-denominated internally.
                    # Preserve any legacy INR balance and add ₹10 equivalent once.
                    conn.execute('UPDATE users SET usdt_balance=ROUND(COALESCE(usdt_balance,0)+?,6) WHERE user_id=?', (10.0 / rate, uid))
                    after = round(before + 10.0, 2)
                    conn.execute("""INSERT INTO top_buyer_rewards
                        (month,user_id,username,full_name,total_spend,total_orders,before_balance,after_balance,reward_inr,account_type)
                        VALUES (?,?,?,?,?,?,?,?,10,?)""",
                        (month, uid, username, full_name, spent, orders, before, after, 'Reseller' if is_reseller else 'User'))
            conn.commit()
        except Exception:
            conn.rollback()
            raise
        return conn.execute("""SELECT month,user_id,username,full_name,total_spend,total_orders,
                                      before_balance,after_balance,account_type FROM top_buyer_rewards WHERE notified=0""").fetchall()


async def monthly_top_buyer_reward_loop(app):
    while True:
        try:
            pending = settle_monthly_top_buyer()
            for month, uid, username, name, spent, orders, before, after, account_type in pending:
                message = ("🏆 <b>MONTHLY TOP BUYER REWARD</b>\n"
                           "━━━━━━━━━━━━━━━━━━━━\n"
                           f"📅 Month: {html.escape(month)} (IST)\n"
                           f"🏷️ Username: {html.escape('@' + username if username else 'None')}\n"
                           f"👤 Buyer Name: {html.escape(name or 'Unknown')}\n"
                           f"🆔 User ID: <code>{uid}</code>\n"
                           f"💎 Account Type: {html.escape(account_type)}\n"
                           f"💰 Total Spend: ₹{spent:,.2f}\n"
                           f"📦 Total Orders: {orders}\n"
                           f"👛 Balance: ₹{before:,.2f}\n"
                           f"🎁 Reward Added: ₹10.00\n"
                           f"✅ After Added: ₹{after:,.2f}")
                await app.bot.send_message(chat_id=ADMIN_ID, text=message, parse_mode='HTML')
                with DB_LOCK:
                    conn = get_db_conn()
                    conn.execute('UPDATE top_buyer_rewards SET notified=1 WHERE month=?', (month,))
                    conn.commit()
        except asyncio.CancelledError:
            raise
        except Exception:
            logging.exception('Monthly top buyer settlement/notification failed; will retry')
        await asyncio.sleep(300)


# ============================================================
# EMBEDDED CHILD BOT MANAGER (single-file deployment)
# ============================================================
"""Child store manager; separate SQLite per child, manual child stock from main store."""
# ============================================================
# CHILD BOT MANAGER (main bot only)
# Every child bot runs THIS file in its own process (STORE_CHILD_BOT=1) with
# its own token, its own admin ID and its own automatically created database.
# Nothing from the main database (users, keys, wallets, orders) is ever copied.
# ============================================================
import sys
from telegram.ext import ApplicationHandlerStop
try:
    from telegram import CopyTextButton as _CopyTextButton
except Exception:  # older python-telegram-bot: fall back to a normal button
    _CopyTextButton = None

ROOT = Path(__file__).resolve().parent
CHILD_DIR = Path(os.getenv('CHILD_STORES_DIR', str(ROOT / 'child_stores')))
REGISTRY = ROOT / 'child_registry.db'
MAIN_DB = Path(DB_PATH).resolve()
OWNER = ADMIN_ID
RUNNING = {}      # bot_id -> asyncio subprocess
WATCHERS = {}     # bot_id -> supervising task (auto-restart on crash)
MAIN_STATES = {}  # owner id -> pending text action
_STOPPING = set()
# Never hand the owner's private keys to a child process.
CHILD_SECRET_ENV = ('STORE_API_KEY', 'GEMINI_API_KEY',
                    'FAMGATEWAY_API_KEY', 'BOT_TOKEN', 'ADMIN_ID', 'ADMIN_USERNAME',
                    'STORE_DB_PATH', 'AUTO_BACKUP_DIR')
TOKEN_RE = re.compile(r'[0-9]{5,20}:[A-Za-z0-9_-]{20,}')


def registry():
    c = sqlite3.connect(str(REGISTRY), timeout=30)
    c.execute('CREATE TABLE IF NOT EXISTS bots (id INTEGER PRIMARY KEY, username TEXT, token TEXT NOT NULL, '
              'admin_id INTEGER NOT NULL, active INTEGER NOT NULL DEFAULT 1)')
    have = {r[1] for r in c.execute('PRAGMA table_info(bots)')}
    for col, ddl in (('owner_id', 'INTEGER'), ('owner_username', 'TEXT'), ('owner_name', 'TEXT'),
                     ('created_at', 'INTEGER'), ('expires_at', 'INTEGER'),   # expires_at NULL = unlimited hosting
                     ('source', "TEXT DEFAULT 'owner'")):
        if col not in have:
            try:
                c.execute(f'ALTER TABLE bots ADD COLUMN {col} {ddl}')
            except sqlite3.OperationalError:
                pass
    c.execute('CREATE TABLE IF NOT EXISTS hosting_reminders (bot_id INTEGER PRIMARY KEY, expiry INTEGER NOT NULL)')
    # Permanent, owner-level trial ledger. Never clear it on visibility changes,
    # hosting expiry, stop/restart, or child-bot deletion.
    c.execute('CREATE TABLE IF NOT EXISTS reseller_trial_usage ('
              'owner_id INTEGER PRIMARY KEY, first_bot_id INTEGER, used_at INTEGER NOT NULL)')
    # Legacy records have no trial-vs-paid flag. Existing reseller bot owners
    # are conservatively treated as having used their first free trial.
    c.execute("INSERT OR IGNORE INTO reseller_trial_usage(owner_id,first_bot_id,used_at) "
              "SELECT owner_id, MIN(id), MIN(COALESCE(created_at, 0)) FROM bots "
              "WHERE source='reseller' AND owner_id IS NOT NULL GROUP BY owner_id")

    c.commit()
    return c


def reg_exec(sql, args=()):
    c = registry()
    try:
        cur = c.execute(sql, args)
        rows = cur.fetchall() if cur.description else []
        c.commit()
        return rows
    finally:
        c.close()


def reseller_trial_used(uid):
    return bool(reg_exec('SELECT 1 FROM reseller_trial_usage WHERE owner_id=?', (int(uid),)))


def claim_reseller_trial(uid, bid):
    """Claim the one-time trial, durable across UI visibility and bot deletion."""
    c = registry()
    try:
        c.execute('BEGIN IMMEDIATE')
        if c.execute('SELECT 1 FROM reseller_trial_usage WHERE owner_id=?', (int(uid),)).fetchone():
            c.rollback()
            return False
        c.execute('INSERT INTO reseller_trial_usage(owner_id,first_bot_id,used_at) VALUES(?,?,?)',
                  (int(uid), int(bid), int(time.time())))
        c.commit()
        return True
    finally:
        c.close()


def child_db_path(bid):
    return CHILD_DIR / f'child_{int(bid)}.db'


def _is_running(bid):
    proc = RUNNING.get(int(bid))
    return bool(proc and proc.returncode is None)


def _child_env(bid, token, admin, username):
    env = {k: v for k, v in os.environ.items() if k not in CHILD_SECRET_ENV}
    env.update({
        'BOT_TOKEN': token,
        'ADMIN_ID': str(admin),
        'ADMIN_USERNAME': '',
        'STORE_DB_PATH': str(child_db_path(bid)),          # separate DB, created automatically
        'MAIN_STORE_DB_PATH': str(MAIN_DB),                # only used for stock + owner wallet
        'STORE_CHILD_BOT': '1',
        'STORE_MANUAL_ONLY': '1',
        'CHILD_BOT_ID': str(bid),
        'CHILD_BOT_USERNAME': username or '',
        'MAIN_BOT_USERNAME': get_setting('bot_public_username', '') or '',
        'MAIN_BOT_NOTIFY_TOKEN': BOT_TOKEN,
        'MAIN_BOT_OWNER_ID': str(ADMIN_ID),
        'AUTO_BACKUP_DIR': str(CHILD_DIR / f'backups_{bid}'),
        'PYTHONUNBUFFERED': '1',
    })
    return env


async def _watch_child(bid):
    delay = 5
    while True:
        rows = reg_exec('SELECT token, admin_id, username, active FROM bots WHERE id=?', (bid,))
        if not rows or not rows[0][3]:
            return
        token, admin, username, _active = rows[0]
        CHILD_DIR.mkdir(parents=True, exist_ok=True)
        started = time.time()
        try:
            proc = await asyncio.create_subprocess_exec(
                sys.executable, str(Path(__file__).resolve()),
                env=_child_env(bid, token, admin, username), cwd=str(ROOT))
        except Exception:
            logging.exception('Child bot %s could not be launched', bid)
            await asyncio.sleep(30)
            continue
        RUNNING[bid] = proc
        await proc.wait()
        RUNNING.pop(bid, None)
        if bid in _STOPPING:
            return
        delay = 5 if time.time() - started > 120 else min(delay * 2, 300)
        logging.warning('Child bot %s exited (code %s); restarting in %ss', bid, proc.returncode, delay)
        await asyncio.sleep(delay)


def start_child(bid):
    bid = int(bid)
    task = WATCHERS.get(bid)
    if task and not task.done():
        return
    WATCHERS[bid] = asyncio.get_running_loop().create_task(_watch_child(bid), name=f'child_bot_{bid}')


async def stop_child(bid):
    bid = int(bid)
    _STOPPING.add(bid)
    try:
        proc = RUNNING.get(bid)
        if proc and proc.returncode is None:
            proc.terminate()
            try:
                await asyncio.wait_for(proc.wait(), 20)
            except asyncio.TimeoutError:
                proc.kill()
                await proc.wait()
        task = WATCHERS.pop(bid, None)
        if task:
            try:
                await asyncio.wait_for(task, 5)
            except Exception:
                task.cancel()
        RUNNING.pop(bid, None)
    finally:
        _STOPPING.discard(bid)


def _child_archive_dir(owner_id):
    return CHILD_DIR / 'saved_bot_data' / str(int(owner_id))


def _archive_child_database(bid, owner_id):
    """Keep a transactionally consistent SQLite backup outside the deleted bot folder."""
    source = child_db_path(bid)
    if not source.exists():
        return None
    folder = _child_archive_dir(owner_id)
    folder.mkdir(parents=True, exist_ok=True)
    target = folder / f'child_{int(bid)}_{int(time.time())}.db'
    with sqlite3.connect(str(source), timeout=30) as origin, sqlite3.connect(str(target), timeout=30) as saved:
        origin.backup(saved)
        integrity = saved.execute('PRAGMA integrity_check').fetchone()
        if not integrity or integrity[0] != 'ok':
            target.unlink(missing_ok=True)
            raise RuntimeError('Child database backup failed integrity check; deletion cancelled')
    return target


def _save_child_snapshot(bid, owner_id, keep=8):
    """Save a consistent, rolling snapshot without deleting the live database."""
    source = child_db_path(bid)
    if not source.is_file():
        return None
    folder = _child_archive_dir(owner_id)
    folder.mkdir(parents=True, exist_ok=True)
    # Write to a temporary path so a crashed backup cannot appear restorable.
    stamp = time.time_ns()
    target = folder / f'child_{int(bid)}_{stamp}.db'
    temporary = folder / f'.child_{int(bid)}_{stamp}.tmp'
    try:
        with sqlite3.connect(str(source), timeout=30) as live, sqlite3.connect(str(temporary), timeout=30) as saved:
            live.backup(saved, pages=256, sleep=0.05)
            if saved.execute('PRAGMA integrity_check').fetchone()[0] != 'ok':
                raise RuntimeError('Child snapshot integrity check failed')
        temporary.replace(target)
    finally:
        temporary.unlink(missing_ok=True)
    # Keep several previous snapshots per bot for recovery, not just one.
    snapshots = sorted(folder.glob(f'child_{int(bid)}_*.db'),
                       key=lambda item: item.stat().st_mtime_ns, reverse=True)
    for old in snapshots[max(1, int(keep)):]:
        old.unlink(missing_ok=True)
    return target


async def _child_snapshot_loop():
    """Periodic normal autosave snapshots, independent of manual ZIP backups."""
    while True:
        try:
            for bid, owner_id, admin_id in reg_exec('SELECT id, owner_id, admin_id FROM bots'):
                if child_db_path(bid).is_file():
                    try:
                        await asyncio.to_thread(_save_child_snapshot, bid, owner_id or admin_id)
                    except Exception:
                        logging.exception('Autosave failed for child bot %s', bid)
        except asyncio.CancelledError:
            raise
        except Exception:
            logging.exception('Child autosave scheduler error')
        await asyncio.sleep(300)


def _restore_child_database(owner_id, new_bid):
    """Restore latest saved data for the same hosting customer, if new DB is absent."""
    target = child_db_path(new_bid)
    if target.exists():
        return False
    folder = _child_archive_dir(owner_id)
    backups = sorted(folder.glob('child_*.db'), key=lambda f: f.stat().st_mtime_ns, reverse=True) if folder.exists() else []
    registered_ids = {int(row[0]) for row in reg_exec('SELECT id FROM bots WHERE owner_id=? OR admin_id=?', (int(owner_id), int(owner_id)))}
    backups = [item for item in backups if not any(item.name.startswith(f'child_{bid}_') for bid in registered_ids)]
    if not backups:
        return False
    target.parent.mkdir(parents=True, exist_ok=True)
    for backup in backups:
        try:
            with sqlite3.connect(str(backup), timeout=30) as saved:
                if saved.execute('PRAGMA integrity_check').fetchone()[0] != 'ok':
                    continue
                with sqlite3.connect(str(target), timeout=30) as restored:
                    saved.backup(restored)
            return True
        except (sqlite3.DatabaseError, OSError):
            logging.exception('Skipping invalid child backup %s', backup)
            target.unlink(missing_ok=True)
    raise RuntimeError('Saved child backups exist but none could be restored')


async def delete_child(bid):
    bid = int(bid)
    record = _bot_row(bid)
    if not record:
        return
    await stop_child(bid)
    # Never unregister or remove data unless its durable backup succeeds.
    await asyncio.to_thread(_save_child_snapshot, bid, int(record[5] or record[3]))
    reg_exec('DELETE FROM bots WHERE id=?', (bid,))
    base = child_db_path(bid)
    for suffix in ('', '-wal', '-shm', '-journal'):
        try:
            Path(str(base) + suffix).unlink()
        except FileNotFoundError:
            pass
        except OSError:
            logging.exception('Could not delete %s', str(base) + suffix)
    # Preserve per-bot automatic backups as well; never delete them here.


async def manager_post_init(application):
    if IS_CHILD_BOT:
        return
    CHILD_DIR.mkdir(parents=True, exist_ok=True)
    for (bid,) in reg_exec('SELECT id FROM bots WHERE active=1 AND (expires_at IS NULL OR expires_at>?)', (int(time.time()),)):
        start_child(bid)
    application.bot_data['child_autosave_task'] = application.create_task(
        _child_snapshot_loop(), name='child_autosave')
    application.bot_data['hosting_expiry_task'] = application.create_task(
        hosting_expiry_loop(application), name='hosting_expiry')


async def manager_post_shutdown(application):
    if IS_CHILD_BOT:
        return
    autosave = application.bot_data.get('child_autosave_task')
    if autosave:
        autosave.cancel()
    task = application.bot_data.get('hosting_expiry_task')
    if task:
        task.cancel()
    for bid in list(RUNNING):
        try:
            await stop_child(bid)
            row = _bot_row(bid)
            if row:
                await asyncio.to_thread(_save_child_snapshot, bid, int(row[5] or row[3]))
        except Exception:
            logging.exception('Could not stop/save child %s', bid)


# ---------------------------------------------------------------- UI
# Premium emoji ids (every id below is already used elsewhere in this file).
# To change an icon everywhere in the bot-manager screens, change its id here.
_RB_E = {
    'bot': '5983399041197675256',   'ok': '5776375003280838798',    'no': '5985346521103604145',
    'warn': '5987718983728503684',  'time': '5985616167740379273',  'clock': '5843799474362652262',
    'key': '6005570495603282482',   'user': '5920344347152224466',   'id': '5879841310902324730',
    'link': '6183854704024364028',  'gem': '5890925363067886150',    'star': '5805553606635559688',
    'fast': '6008104758236156926',  'tool': '5116240346656801621',   'gear': '5988023995125993550',
    'stats': '5956561916573782596', 'box': '6037249452824072506',    'money': '5987583383021034169',
    'help': '6041921818896372382',  'point': '5963087934696459905',  'wave': '5994502837327892086',
    'ban': '5774077015388852135',
    'create_bot_menu': '5931415565955503486',
    'refresh_bot': '5433878454078556670', 'restart_bot': '6008104758236156926',
    'wallet_bot': '5987583383021034169', 'upi_bot': '6183574246954901047',
    'replace_token': '6005570495603282482',
    'delete_bot': '6183453343625518791', 'wallet_safe': '5987583383021034169',
}


def _e(name, fallback):
    return custom_emoji(_RB_E[name], fallback)


def _pbtn(text, cb, icon=None, style=None):
    """Callback button: premium icon always; style follows the button-colour setting."""
    if premium_enabled():
        kw = {}
        if 'back' in str(cb).lower() or 'cancel' in str(cb).lower() or re.search(r'\b(back|cancel)\b', str(text), re.I):
            style, icon = 'danger', 'no'
        if style and button_colors_enabled():
            kw['style'] = style
        if icon:
            kw['icon_custom_emoji_id'] = _RB_E[icon]
        return InlineKeyboardButton(_clean_button_label(text) or str(text), callback_data=cb, api_kwargs=kw)
    return InlineKeyboardButton(normal_button_label(text, cb), callback_data=cb)


def _purl(text, url, icon=None, style=None):
    if premium_enabled():
        kw = {}
        # URL buttons have no callback data; inspect their own label instead.
        if re.search(r'\b(back|cancel)\b', str(text), re.I):
            style, icon = 'danger', 'no'
        if style and button_colors_enabled():
            kw['style'] = style
        if icon:
            kw['icon_custom_emoji_id'] = _RB_E[icon]
        return InlineKeyboardButton(_clean_button_label(text) or str(text), url=url, api_kwargs=kw)
    return InlineKeyboardButton(normal_button_label(text, url=url), url=url)


# ------------------------------------------------------------ hosting helpers
IST = timezone(timedelta(hours=5, minutes=30))
_BOT_COLS = 'id, username, token, admin_id, active, owner_id, owner_username, owner_name, created_at, expires_at, source'
# row indexes: 0 id, 1 username, 2 token, 3 admin_id, 4 active, 5 owner_id, 6 owner_username,
#              7 owner_name, 8 created_at, 9 expires_at (NULL = unlimited), 10 source ('owner' / 'reseller')


def _bot_row(bid):
    rows = reg_exec(f'SELECT {_BOT_COLS} FROM bots WHERE id=?', (int(bid),))
    return rows[0] if rows else None


def _fmt_ts(ts):
    return datetime.fromtimestamp(int(ts), IST).strftime('%d %b %Y, %I:%M %p IST')


def _fmt_span(sec):
    sec = max(0, int(sec))
    d, rem = divmod(sec, 86400)
    h, rem = divmod(rem, 3600)
    m = rem // 60
    parts = []
    if d:
        parts.append(f'{d} day' + ('s' if d != 1 else ''))
    if h:
        parts.append(f'{h}h')
    if m or not parts:
        parts.append(f'{m}m')
    return ' '.join(parts)


def _hosting_default():
    """Hosting time given to every NEW reseller bot (admin can change it). Default 1 day."""
    try:
        return max(60, int(float(get_setting('hosting_default_seconds', '86400'))))
    except (TypeError, ValueError):
        return 86400


def _reseller_bots_enabled():
    return get_setting('reseller_bot_enabled', '1') == '1'


def _reseller_bot_limit():
    try:
        return max(1, int(get_setting('reseller_bot_limit', '1')))
    except (TypeError, ValueError):
        return 1


def _expiry_text(expires_at):
    if expires_at is None:
        return f'{_e("star", "♾")} Unlimited'
    left = int(expires_at) - int(time.time())
    if left <= 0:
        return f'{_e("no", "❌")} Expired ({_fmt_ts(expires_at)})'
    return f'{_fmt_span(left)} left (till {_fmt_ts(expires_at)})'


_DUR_RE = re.compile(r'(\d+(?:\.\d+)?)\s*(m|min|mins|minute|minutes|h|hr|hrs|hour|hours|d|day|days|w|week|weeks)?')


def parse_hosting_duration(text):
    """'30m', '12h', '2d', '1w' or a bare number (= days) -> seconds. 'unlimited' -> None."""
    t = (text or '').strip().lower()
    if t in ('unlimited', 'forever', 'never', 'inf', 'infinite'):
        return None
    m = _DUR_RE.fullmatch(t)
    if not m:
        raise ValueError('Send a time like 12h, 1d, 7d or 2w (or the word unlimited).')
    unit = (m.group(2) or 'd')[0]
    secs = int(float(m.group(1)) * {'m': 60, 'h': 3600, 'd': 86400, 'w': 604800}[unit])
    if secs < 60:
        raise ValueError('Minimum hosting time is 1 minute.')
    if secs > 3650 * 86400:
        raise ValueError('Maximum is 10 years. Send "unlimited" for no expiry.')
    return secs


async def _notify_bot_owner(bot, row, text):
    """Tell the reseller who owns this bot (reseller bots only). Never raises."""
    try:
        if row and (row[10] or 'owner') == 'reseller' and row[5]:
            await bot.send_message(int(row[5]), text, parse_mode='HTML')
    except Exception:
        logging.debug('Could not notify bot owner', exc_info=True)


async def _apply_expiry(context, bid, new_exp):
    """Set a new hosting expiry. A bot that was switched off because it expired is switched back on."""
    row = _bot_row(bid)
    if not row:
        return False
    now = int(time.time())
    was_expired_off = (not row[4]) and row[9] is not None and int(row[9]) <= now
    reg_exec('UPDATE bots SET expires_at=? WHERE id=?', (new_exp, int(bid)))
    started = False
    if was_expired_off and (new_exp is None or int(new_exp) > now):
        reg_exec('UPDATE bots SET active=1 WHERE id=?', (int(bid),))
        start_child(bid)
        started = True
    await _notify_bot_owner(
        context.bot, row,
        f'{_e("time", "⏱")} <b>HOSTING UPDATED</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
        f'{_e("bot", "🤖")} Bot: @{html.escape(str(row[1] or "bot"))}\n'
        f'{_e("clock", "⏱")} Hosting: {_expiry_text(new_exp)}'
        + (f'\n{_e("ok", "✅")} Your bot is running again.' if started else ''))
    return started


async def hosting_expiry_loop(application):
    """Every 30s: switch off any bot whose hosting time has ended and tell the reseller + admin."""
    while True:
        try:
            now = int(time.time())
            # Send one reminder per bot/expiry, in the final 12 hours.
            for (bid,) in reg_exec('SELECT id FROM bots WHERE active=1 AND expires_at IS NOT NULL AND expires_at>? AND expires_at<=?', (now, now+43200)):
                row = _bot_row(bid)
                if not row or (row[10] or 'owner') != 'reseller':
                    continue
                expiry = int(row[9])
                prior = reg_exec('SELECT expiry FROM hosting_reminders WHERE bot_id=?', (bid,))
                if prior and int(prior[0][0]) == expiry:
                    continue
                # Only mark sent after a successful delivery; transient failures retry.
                try:
                    await application.bot.send_message(int(row[5]),
                        f'{_e("warn", "⚠️")} <b>HOSTING EXPIRING SOON</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                        f'{_e("bot", "🤖")} Bot: @{html.escape(str(row[1] or "bot"))}\n'
                        f'{_e("time", "⏱")} Time left: {_fmt_span(expiry-now)}\n\n'
                        'Use Renew Hosting to extend your plan.', parse_mode='HTML',
                        reply_markup=InlineKeyboardMarkup([[_pbtn('Renew Hosting', f'rb_plans_{int(bid)}', 'money', 'success')]]))
                    await application.bot.send_message(
                        OWNER,
                        f'{_e("warn", "⚠️")} <b>CHILD BOT HOSTING EXPIRING</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                        f'{_e("bot", "🤖")} Bot: @{html.escape(str(row[1] or "bot"))}\n'
                        f'{_e("user", "👤")} Owner ID: <code>{row[5]}</code>\n'
                        f'{_e("time", "⏱")} Remaining: {_fmt_span(expiry-now)}',
                        parse_mode='HTML',
                        reply_markup=InlineKeyboardMarkup([[_pbtn('Manage Hosting', f'mb_view_{int(bid)}', 'gear', 'primary')]]))
                    reg_exec('INSERT OR REPLACE INTO hosting_reminders(bot_id,expiry) VALUES(?,?)', (bid,expiry))
                except Exception:
                    logging.warning('Hosting reminder delivery failed for bot %s', bid, exc_info=True)
            for (bid,) in reg_exec('SELECT id FROM bots WHERE active=1 AND expires_at IS NOT NULL AND expires_at<=?', (now,)):
                row = _bot_row(bid)
                reg_exec('UPDATE bots SET active=0 WHERE id=?', (bid,))
                await stop_child(bid)
                if not row:
                    continue
                uname = html.escape(str(row[1] or 'bot'))
                await _notify_bot_owner(
                    application.bot, row,
                    f'{_e("warn", "⚠️")} <b>HOSTING EXPIRED</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                    f'{_e("bot", "🤖")} Your bot @{uname} has been switched off.\n'
                    f'{_e("help", "🎧")} Contact the admin to extend your hosting.')
                if (row[10] or 'owner') == 'reseller':
                    try:
                        await application.bot.send_message(
                            OWNER,
                            f'{_e("warn", "⚠️")} <b>HOSTING EXPIRED</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                            f'{_e("bot", "🤖")} @{uname} (owner ID <code>{row[5]}</code>) was switched off automatically.',
                            parse_mode='HTML',
                            reply_markup=InlineKeyboardMarkup([[_pbtn('Open Bot', f'mb_view_{int(bid)}', 'bot', 'primary')]]))
                    except Exception:
                        logging.debug('Could not alert admin about expiry', exc_info=True)
        except asyncio.CancelledError:
            raise
        except Exception:
            logging.exception('Hosting expiry check failed')
        await asyncio.sleep(30)


# ------------------------------------------------------------ owner manager UI
def manager_home_text():
    rows = reg_exec('SELECT id, source FROM bots')
    on = sum(1 for bid, _s in rows if _is_running(bid))
    resellers = sum(1 for _b, s in rows if (s or 'owner') == 'reseller')
    return (f'{_e("bot", "🤖")} <b>CHILD BOT MANAGER</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
            f'{_e("stats", "📊")} Total: <b>{len(rows)}</b> | Running: <b>{on}</b> | Reseller bots: <b>{resellers}</b>\n'
            f'{_e("time", "⏱")} Default hosting for new reseller bots: <b>{_fmt_span(_hosting_default())}</b>\n'
            f'{_e("gem", "💎")} Reseller bot creation: <b>{"ON" if _reseller_bots_enabled() else "OFF"}</b>\n\n'
            'Every child bot is a full copy of this bot with its <b>own separate database</b>. '
            'Manual keys only, no API. Child purchases are paid from the child admin\'s balance on this bot.')


def manager_keyboard():
    return InlineKeyboardMarkup([
        [_pbtn('➕ Create Child Bot', 'mb_add', 'ok', 'success')],
        [_pbtn('🤖 My Child Bots', 'mb_list', 'bot', 'primary')],
        [_pbtn('⏱ Default Hosting Time', 'mb_deftime', 'time', 'primary')],
        [_pbtn('Hosting Plan Prices', 'mb_prices', 'money', 'primary')],
        [_pbtn('Create Bot Visibility: ' + bot_creation_visibility().upper(), 'mb_visibility', 'bot', 'primary')],
        [_pbtn(f'💎 Reseller Bot Creation: {"ON" if _reseller_bots_enabled() else "OFF"}', 'mb_togglerb', 'gem',
               'success' if _reseller_bots_enabled() else 'danger')],
        [back_button('admin_back_panel')],
    ])


def _bot_view(bid):
    row = _bot_row(bid)
    if not row:
        return None
    _id, username, _tok, admin, active, owner_id, owner_un, owner_name, created, expires, source = row
    source = source or 'owner'
    running = _is_running(bid)
    dbfile = child_db_path(bid)
    size = f'{dbfile.stat().st_size / 1024:.0f} KB' if dbfile.exists() else 'created on first start'
    if running:
        status = f'{_e("ok", "🟢")} Running'
    elif active:
        status = f'{_e("warn", "🟡")} Starting / restarting'
    else:
        status = f'{_e("no", "🔴")} Off'
    lines = [f'{_e("bot", "🤖")} <b>CHILD BOT</b>\n━━━━━━━━━━━━━━━━━━━━\n',
             f'{_e("link", "🏷")} Bot: @{html.escape(str(username or "unknown"))}',
             f'{_e("id", "🆔")} Bot ID: <code>{int(bid)}</code>  <i>(tap to copy)</i>',
             f'{_e("gem", "👑")} Admin ID: <code>{int(admin)}</code>']
    if source == 'reseller':
        uname = f' (@{html.escape(str(owner_un))})' if owner_un else ''
        lines.append(f'{_e("user", "👤")} Reseller: {html.escape(str(owner_name or "User"))}{uname} — <code>{owner_id}</code>')
    if created:
        lines.append(f'{_e("clock", "🕐")} Created: {_fmt_ts(created)}')
    lines.append(f'{_e("time", "⏱")} Hosting: {_expiry_text(expires)}')
    lines.append(f'{_e("box", "🗄")} Database: <code>{html.escape(dbfile.name)}</code> ({size}, separate)')
    lines.append(f'{_e("stats", "📡")} Status: {status}')
    text = '\n'.join(lines)
    if _CopyTextButton is not None:
        copy_btn = InlineKeyboardButton('📋 Copy Bot ID', copy_text=_CopyTextButton(text=str(int(bid))))
    else:
        copy_btn = _pbtn('📋 Copy Bot ID', f'mb_copy_{int(bid)}', 'id')
    on = bool(running or active)
    kb = [
        [copy_btn],
        [_pbtn('⛔ Turn OFF' if on else '✅ Turn ON', f'mb_stop_{int(bid)}' if on else f'mb_start_{int(bid)}',
               'no' if on else 'ok', 'danger' if on else 'success'),
         _pbtn('🔄 Restart', f'mb_restart_{int(bid)}', 'fast', 'primary')],
        [_pbtn('⏱ Hosting Time', f'mb_time_{int(bid)}', 'time', 'primary')],
        [_pbtn('🗑 Remove Bot', f'mb_del_{int(bid)}', 'ban', 'danger')],
        [back_button('mb_list')],
    ]
    return text, InlineKeyboardMarkup(kb)


async def _mb_edit(q, text, markup):
    try:
        await q.edit_message_text(text, parse_mode='HTML', reply_markup=markup)
    except Exception as exc:
        if 'not modified' in str(exc).lower():
            return
        await q.message.reply_text(text, parse_mode='HTML', reply_markup=markup)


async def _mb_show_list(q):
    rows = reg_exec("SELECT id, username, source FROM bots ORDER BY id DESC LIMIT 90")
    head = f'{_e("bot", "🤖")} <b>MY CHILD BOTS</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
    if not rows:
        return await _mb_edit(q, head + 'No child bots yet.',
                              InlineKeyboardMarkup([[_pbtn('➕ Create Child Bot', 'mb_add', 'ok', 'success')],
                                                    [back_button('admin_child_manager')]]))
    kb = [[_pbtn(f'{"🟢" if _is_running(bid) else "🔴"} @{(name or "unknown")[:30]}'
                 + (' 💎' if (src or 'owner') == 'reseller' else ''), f'mb_view_{bid}',
                 'ok' if _is_running(bid) else 'no')] for bid, name, src in rows]
    kb.append([back_button('admin_child_manager')])
    await _mb_edit(q, head + f'Tap a bot to manage it.  {_e("gem", "💎")} = reseller bot.', InlineKeyboardMarkup(kb))


async def _mb_show_bot(q, bid):
    view = _bot_view(bid)
    if not view:
        return await _mb_show_list(q)
    await _mb_edit(q, view[0], view[1])


async def _mb_show_time(q, bid):
    row = _bot_row(bid)
    if not row:
        return await _mb_show_list(q)
    b = int(bid)
    text = (f'{_e("time", "⏱")} <b>HOSTING TIME</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
            f'{_e("bot", "🤖")} Bot: @{html.escape(str(row[1] or "unknown"))}\n'
            f'{_e("clock", "⏱")} Now: {_expiry_text(row[9])}\n\n'
            f'<b>Add</b> extends the current end time. <b>Set exact</b> restarts the timer from now. '
            f'When the time ends the bot is switched off automatically.')
    kb = [
        [_pbtn('+1 Day', f'mb_ext_86400_{b}', 'ok', 'success'), _pbtn('+7 Days', f'mb_ext_604800_{b}', 'ok', 'success')],
        [_pbtn('+30 Days', f'mb_ext_2592000_{b}', 'ok', 'success'), _pbtn('✏️ Custom Add', f'mb_cadd_{b}', 'gear', 'primary')],
        [_pbtn('🎯 Set Exact Time', f'mb_cset_{b}', 'time', 'primary'), _pbtn('♾ Unlimited', f'mb_unl_{b}', 'star', 'primary')],
        [back_button(f'mb_view_{b}')],
    ]
    await _mb_edit(q, text, InlineKeyboardMarkup(kb))


async def manager_click(update, context):
    q = update.callback_query
    if q.from_user.id != OWNER or IS_CHILD_BOT:
        await q.answer('Owner only', show_alert=True)
        raise ApplicationHandlerStop
    data = q.data or ''
    uid = q.from_user.id
    try:
        tail = data.rsplit('_', 1)[-1]
        bid = int(tail) if tail.isdigit() else None
        if data.startswith('mb_copy_') and bid is not None:
            await q.answer(f'Bot ID: {bid}', show_alert=True)
            await q.message.reply_text(f'<code>{bid}</code>', parse_mode='HTML')
            raise ApplicationHandlerStop
        await q.answer()
        if data == 'mb_home':
            MAIN_STATES.pop(uid, None)
            await _mb_edit(q, manager_home_text(), manager_keyboard())
        elif data == 'mb_add':
            MAIN_STATES[uid] = 'add'
            await _mb_edit(q, f'{_e("ok", "➕")} <b>CREATE CHILD BOT</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                              'Send the new bot\'s <b>BOT TOKEN</b> and the <b>ADMIN USER ID</b> separated by a space.\n\n'
                              '<code>123456:ABC-token 987654321</code>\n\n'
                              'The admin must also have /start-ed this main bot and hold balance here, because '
                              'child purchases are paid from that wallet. Your token message is deleted automatically.\n\n'
                              'Bots you create here have <b>unlimited hosting</b> until you set a time.',
                           InlineKeyboardMarkup([[_pbtn('❌ Cancel', 'mb_home', 'no', 'danger')]]))
        elif data == 'mb_visibility':
            rows = [[_pbtn(label, 'mb_vis_' + mode, icon, 'success' if bot_creation_visibility() == mode else 'primary')]
                    for mode, label, icon in [('all','All Users + Resellers','user'), ('user','Only Users','user'), ('reseller','Only Resellers','gem'), ('off','Disabled','no')]]
            rows.append([back_button('mb_home')])
            await _mb_edit(q, _e('bot','🤖') + ' <b>CREATE BOT VISIBILITY</b>\n\nChoose who sees the last menu button.', InlineKeyboardMarkup(rows))
        elif data.startswith('mb_vis_'):
            mode = data[7:]
            if mode in ('all','user','reseller','off'):
                set_setting('create_bot_visibility', mode)
            await _mb_edit(q, manager_home_text(), manager_keyboard())
        elif data == 'mb_prices':
            await _mb_edit(q, hosting_prices_text(), hosting_prices_keyboard())
        elif data == 'mb_planadd':
            MAIN_STATES[uid] = ('hosting_add',)
            await _mb_edit(q, f'{_e("time", "⏱")} <b>ADD HOSTING PLAN</b>\n\nSend duration in days (1–3650).', InlineKeyboardMarkup([[_pbtn('Cancel', 'mb_prices', 'no', 'danger')]]))
        elif data == 'mb_plandelete':
            kb = [[_pbtn(f'Delete {d} Days', f'mb_plandel_{d}', 'no', 'danger')] for d in HOSTING_DAYS]
            kb.append([_pbtn('Back', 'mb_prices', 'no', 'danger')])
            await _mb_edit(q, f'{_e("no", "🗑")} <b>DELETE HOSTING PLAN</b>\n\nSelect a plan to remove. Existing subscriptions are not changed.', InlineKeyboardMarkup(kb))
        elif data.startswith('mb_plandel_') and bid in HOSTING_DAYS:
            days = [d for d in HOSTING_DAYS if d != bid]
            set_setting('hosting_plan_days_v2', json.dumps(days))
            await _mb_edit(q, hosting_prices_text(), hosting_prices_keyboard())
        elif data.startswith('mb_priceedit_') and bid in HOSTING_DAYS:
            MAIN_STATES[uid] = ('price', bid)
            await _mb_edit(q, f'{_e("money", "💰")} <b>SET HOSTING PRICE</b>\n━━━━━━━━━━━━━━━━━━━━\n\n{bid} Days: ₹{hosting_price(bid):.2f}\n\nSend the new price in INR (0 disables this plan).', InlineKeyboardMarkup([[_pbtn('Cancel', 'mb_prices', 'no', 'danger')]]))
        elif data == 'mb_list':
            await _mb_show_list(q)
        elif data.startswith('mb_view_') and bid is not None:
            await _mb_show_bot(q, bid)
        elif data.startswith('mb_stop_') and bid is not None:
            row = _bot_row(bid)
            reg_exec('UPDATE bots SET active=0 WHERE id=?', (bid,))
            await stop_child(bid)
            if row:
                await _notify_bot_owner(context.bot, row,
                                        f'{_e("no", "⛔")} <b>BOT SWITCHED OFF</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                                        f'{_e("bot", "🤖")} Your bot @{html.escape(str(row[1] or "bot"))} was switched off by the admin.')
            await _mb_show_bot(q, bid)
        elif data.startswith('mb_start_') and bid is not None:
            row = _bot_row(bid)
            if row and row[9] is not None and int(row[9]) <= int(time.time()):
                reg_exec('UPDATE bots SET expires_at=? WHERE id=?', (int(time.time()) + _hosting_default(), bid))
            reg_exec('UPDATE bots SET active=1 WHERE id=?', (bid,))
            start_child(bid)
            if row:
                row2 = _bot_row(bid)
                await _notify_bot_owner(context.bot, row2,
                                        f'{_e("ok", "✅")} <b>BOT SWITCHED ON</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                                        f'{_e("bot", "🤖")} Your bot @{html.escape(str(row2[1] or "bot"))} is running.\n'
                                        f'{_e("time", "⏱")} Hosting: {_expiry_text(row2[9])}')
            await asyncio.sleep(1.5)
            await _mb_show_bot(q, bid)
        elif data.startswith('mb_restart_') and bid is not None:
            await stop_child(bid)
            reg_exec('UPDATE bots SET active=1 WHERE id=?', (bid,))
            start_child(bid)
            await asyncio.sleep(1.5)
            await _mb_show_bot(q, bid)
        elif data.startswith('mb_time_') and bid is not None:
            await _mb_show_time(q, bid)
        elif data.startswith('mb_ext_') and bid is not None:
            secs = int(data.split('_')[2])
            row = _bot_row(bid)
            if row:
                now = int(time.time())
                base = max(now, int(row[9])) if row[9] is not None else now
                await _apply_expiry(context, bid, base + secs)
            await _mb_show_time(q, bid)
        elif data.startswith('mb_unl_') and bid is not None:
            await _apply_expiry(context, bid, None)
            await _mb_show_time(q, bid)
        elif data.startswith('mb_cadd_') and bid is not None:
            MAIN_STATES[uid] = ('cadd', bid)
            await _mb_edit(q, f'{_e("gear", "✏️")} <b>CUSTOM ADD</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                              'Send how much time to <b>add</b>, e.g. <code>12h</code>, <code>3d</code>, <code>2w</code> '
                              '(a bare number means days).',
                           InlineKeyboardMarkup([[_pbtn('❌ Cancel', f'mb_time_{bid}', 'no', 'danger')]]))
        elif data.startswith('mb_cset_') and bid is not None:
            MAIN_STATES[uid] = ('cset', bid)
            await _mb_edit(q, f'{_e("time", "🎯")} <b>SET EXACT TIME</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                              'Send the hosting time <b>from now</b>, e.g. <code>12h</code>, <code>1d</code>, <code>30d</code>, '
                              'or <code>unlimited</code>. This replaces the current end time.',
                           InlineKeyboardMarkup([[_pbtn('❌ Cancel', f'mb_time_{bid}', 'no', 'danger')]]))
        elif data == 'mb_deftime':
            await _mb_edit(q, f'{_e("time", "⏱")} <b>DEFAULT HOSTING TIME</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                              f'Current: <b>{_fmt_span(_hosting_default())}</b>\n\n'
                              'Every <b>new</b> reseller bot gets this much hosting. Bots that already exist are not changed '
                              '(change those from their own Hosting Time screen).',
                           InlineKeyboardMarkup([
                               [_pbtn('1 Day', 'mb_def_86400', 'time', 'success'), _pbtn('3 Days', 'mb_def_259200', 'time', 'success')],
                               [_pbtn('7 Days', 'mb_def_604800', 'time', 'success'), _pbtn('30 Days', 'mb_def_2592000', 'time', 'success')],
                               [_pbtn('✏️ Custom', 'mb_defcustom', 'gear', 'primary')],
                               [back_button('mb_home')]]))
        elif data.startswith('mb_def_') and bid is not None:
            set_setting('hosting_default_seconds', bid)
            await _mb_edit(q, manager_home_text(), manager_keyboard())
        elif data == 'mb_defcustom':
            MAIN_STATES[uid] = ('def',)
            await _mb_edit(q, f'{_e("gear", "✏️")} <b>CUSTOM DEFAULT</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                              'Send the default hosting time for new reseller bots, e.g. <code>12h</code>, <code>1d</code>, <code>7d</code>.',
                           InlineKeyboardMarkup([[_pbtn('❌ Cancel', 'mb_deftime', 'no', 'danger')]]))
        elif data == 'mb_togglerb':
            set_setting('reseller_bot_enabled', '0' if _reseller_bots_enabled() else '1')
            await _mb_edit(q, manager_home_text(), manager_keyboard())
        elif data.startswith('mb_delyes_') and bid is not None:
            row = _bot_row(bid)
            await delete_child(bid)
            if row:
                await _notify_bot_owner(context.bot, row,
                                        f'{_e("ban", "🗑")} <b>BOT REMOVED</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                                        f'{_e("bot", "🤖")} Your bot @{html.escape(str(row[1] or "bot"))} was removed by the admin.')
            await _mb_show_list(q)
        elif data.startswith('mb_del_') and bid is not None:
            rows = reg_exec('SELECT username FROM bots WHERE id=?', (bid,))
            if not rows:
                await _mb_show_list(q)
            else:
                await _mb_edit(q, f'{_e("ban", "🗑")} <b>REMOVE @{html.escape(str(rows[0][0] or "bot"))}?</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                                  'The bot will stop and its database will be <b>saved as a backup</b>. '
                                  'The same owner can restore the saved data on re-hosting.',
                               InlineKeyboardMarkup([[_pbtn('✅ Yes, Remove', f'mb_delyes_{bid}', 'ok', 'danger'),
                                                      _pbtn('↩️ No', f'mb_view_{bid}', 'no', 'success')]]))
    except ApplicationHandlerStop:
        raise
    except Exception:
        logging.exception('Child manager action failed')
        try:
            await q.message.reply_text('❌ Action failed. Check the logs.')
        except Exception:
            pass
    raise ApplicationHandlerStop


async def manager_text(update, context):
    uid = update.effective_user.id
    if IS_CHILD_BOT or uid != OWNER or uid not in MAIN_STATES:
        return
    state = MAIN_STATES.pop(uid, None)
    value = (update.effective_message.text or '').strip()
    markup = manager_keyboard()

    if isinstance(state, tuple) and state[0] == 'hosting_add':
        try:
            days = int(value)
            if not 1 <= days <= 3650 or days in HOSTING_DAYS:
                raise ValueError()
            set_setting('hosting_plan_days_v2', json.dumps(sorted([*HOSTING_DAYS, days])))
            msg = f'{_e("ok", "✅")} <b>{days}-day hosting plan added.</b>\nSelect it to set its price.'
        except ValueError:
            msg = f'{_e("no", "❌")} Enter a new duration between 1 and 3650 days.'
        await context.bot.send_message(uid, msg, parse_mode='HTML', reply_markup=hosting_prices_keyboard())
        raise ApplicationHandlerStop
    # ---- hosting-time and plan-price inputs
    if isinstance(state, tuple) and state[0] == 'price':
        days = state[1]
        try:
            price = round(float(value), 2)
            if not 0 <= price <= 100000:
                raise ValueError()
            set_setting(f'hosting_price_{days}', price)
            msg = f'{_e("ok", "✅")} <b>Hosting Price Saved</b>\n{days} Days: ₹{price:.2f}'
        except ValueError:
            msg = f'{_e("no", "❌")} Enter a valid price from 0 to 100000.'
        await context.bot.send_message(uid, msg, parse_mode='HTML', reply_markup=hosting_prices_keyboard())
        raise ApplicationHandlerStop
    if isinstance(state, tuple):
        kind = state[0]
        bid = state[1] if len(state) > 1 else None
        markup = InlineKeyboardMarkup([[back_button(f'mb_time_{bid}' if bid else 'mb_deftime')]])
        try:
            secs = parse_hosting_duration(value)
            if kind == 'def':
                if secs is None:
                    raise ValueError('The default time cannot be unlimited.')
                set_setting('hosting_default_seconds', secs)
                msg = f'{_e("ok", "✅")} Default hosting for new reseller bots is now <b>{_fmt_span(secs)}</b>.'
            else:
                row = _bot_row(bid)
                if not row:
                    raise ValueError('That bot no longer exists.')
                now = int(time.time())
                if kind == 'cadd':
                    if secs is None:
                        raise ValueError('To add time, send a duration like 12h or 3d.')
                    new_exp = (max(now, int(row[9])) if row[9] is not None else now) + secs
                else:
                    new_exp = None if secs is None else now + secs
                await _apply_expiry(context, bid, new_exp)
                msg = (f'{_e("ok", "✅")} Hosting updated for @{html.escape(str(row[1] or "bot"))}.\n'
                       f'{_e("time", "⏱")} Now: {_expiry_text(new_exp)}')
        except ValueError as exc:
            msg = f'{_e("no", "❌")} {html.escape(str(exc))}'
        await context.bot.send_message(uid, msg, parse_mode='HTML', reply_markup=markup)
        raise ApplicationHandlerStop

    # ---- create a child bot by hand: "<token> <admin id>"
    try:
        parts = value.split()
        if len(parts) != 2:
            raise ValueError('Send the token and the admin user ID, separated by a space.')
        token, admin_s = parts
        if not TOKEN_RE.fullmatch(token):
            raise ValueError('That does not look like a valid bot token.')
        if not admin_s.isdigit() or int(admin_s) <= 0:
            raise ValueError('Admin user ID must be a number.')
        admin = int(admin_s)
        from telegram import Bot
        async with Bot(token) as b:
            me = await b.get_me()
        if me.id == context.bot.id:
            raise ValueError('The main bot cannot be a child bot.')
        if reg_exec('SELECT 1 FROM bots WHERE id=?', (me.id,)):
            raise ValueError('This bot is already registered.')
        reg_exec("INSERT INTO bots(id, username, token, admin_id, active, created_at, source) VALUES(?,?,?,?,1,?,'owner')",
                 (me.id, me.username, token, admin, int(time.time())))
        start_child(me.id)
        has_wallet = bool(get_db_conn().execute('SELECT 1 FROM users WHERE user_id=?', (admin,)).fetchone())
        msg = (f'{_e("ok", "✅")} <b>@{html.escape(me.username or "bot")}</b> created with its own separate database.\n\n'
               f'{_e("id", "🆔")} Bot ID: <code>{me.id}</code>\n{_e("gem", "👑")} Admin ID: <code>{admin}</code>'
               + ('' if has_wallet else f'\n\n{_e("warn", "⚠️")} This admin has not started the main bot yet, so there is no wallet to pay from.'))
        markup = InlineKeyboardMarkup([[_pbtn('🤖 Open Bot', f'mb_view_{me.id}', 'bot', 'primary')],
                                       [_pbtn('🏠 Manager', 'mb_home', 'bot')]])
        try:
            await update.effective_message.delete()  # remove the message containing the token
        except Exception:
            pass
    except ValueError as exc:
        msg = f'{_e("no", "❌")} {html.escape(str(exc))}'
    except Exception:
        logging.exception('Create child bot failed')
        msg = f'{_e("no", "❌")} Could not create the bot. Check that the token is correct and the bot is not used elsewhere.'
    await context.bot.send_message(uid, msg, parse_mode='HTML', reply_markup=markup)
    raise ApplicationHandlerStop


# ------------------------------------------------------------ reseller self-service
RB_STATES = {}   # reseller user id -> 'token' (waiting for their bot token)
RB_CHECKOUT = {}  # user -> selected hosting plan; charged only after verified token
RB_UPI_PENDING = {}  # uid -> (plan days, expected INR, initiation timestamp)



def _user_flags(uid):
    """(is_banned, is_reseller) from the main database."""
    r = get_db_conn().execute('SELECT COALESCE(is_banned,0), COALESCE(is_reseller,0) FROM users WHERE user_id=?',
                              (int(uid),)).fetchone()
    return (int(r[0]), int(r[1])) if r else (0, 0)


def _rb_count(uid):
    return int(reg_exec("SELECT COUNT(*) FROM bots WHERE owner_id=? AND source='reseller'", (int(uid),))[0][0])


async def _rb_show_home(q, uid):
    rows = reg_exec("SELECT id FROM bots WHERE owner_id=? AND source='reseller' ORDER BY id DESC", (int(uid),))
    if rows:
        parts = [f'{_e("box", "📂")} <b>MY BOTS</b>\n━━━━━━━━━━━━━━━━━━━━\n']
        for (bid,) in rows:
            row = _bot_row(bid)
            if not row:
                continue
            running = _is_running(bid)
            parts.append(f'{_e("link", "🏷")} Bot: @{html.escape(str(row[1] or "unknown"))}\n'
                         f'{_e("ok", "🟢") if running else (_e("warn", "🟡") if row[4] else _e("no", "🔴"))} Status: {"Running" if running else ("Starting / Restarting" if row[4] else "Stopped")}\n'
                         f'{_e("time", "⏱")} Hosting: {_expiry_text(row[9])}\n')
        parts.append(f'{_e("help", "🎧")} Choose Renew Hosting to extend your bot.')
        kb = [[_pbtn('Refresh', 'rb_home', 'refresh_bot', 'primary')]]
        for (bid,) in rows:
            record = _bot_row(bid)
            if not record:
                continue
            enabled = bool(record[4])
            live = _is_running(bid)
            if enabled:
                kb.append([_pbtn('Stop Bot', f'rb_stop_{bid}', 'no', 'danger'),
                           _pbtn('Restart Bot', f'rb_restart_{bid}', 'restart_bot', 'primary')])
            else:
                kb.append([_pbtn('▶️ Start Bot', f'rb_start_{bid}', 'ok', 'success')])

        for (bid,) in rows:
            kb.append([_pbtn('Replace Token', f'rb_replace_{bid}', 'replace_token', 'primary')])
        for (bid,) in rows:
            if any(hosting_price(d) > 0 for d in HOSTING_DAYS):
                kb.append([_pbtn(f'Renew @{_bot_row(bid)[1]}', f'rb_plans_{bid}', 'time', 'success')])
        for (bid,) in rows:
            kb.append([_pbtn('Delete Bot', f'rb_delete_{bid}', 'delete_bot', 'danger')])
        for (bid,) in rows:
            row = _bot_row(bid)
            if row and row[1]:
                kb.append([_purl(f'Open @{row[1]}', f'https://t.me/{row[1]}', 'bot', 'success')])
        if can_see_create_bot(bool(_user_flags(uid)[1])) and _rb_count(uid) < _reseller_bot_limit():
            kb.append([_pbtn('➕ Create Another Bot', 'rb_new', 'create_bot_menu', 'primary')])
        kb.append([back_button('main_menu')])
        return await _mb_edit(q, '\n'.join(parts), InlineKeyboardMarkup(kb))
    text = (f'{_e("star", "🌟")} <b>CREATE YOUR OWN STORE BOT</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
            f'{_e("bot", "🤖")} Get your own Telegram store bot — same design and admin panel as this one.\n'
            f'{_e("box", "🗄")} Your bot has its own separate database (users, orders, prices).\n'
            f'{_e("key", "🔑")} Keys come from the main store and are paid from <b>your wallet here</b>, '
            f'so keep balance in this bot.\n'
            + (f'{_e("time", "⏱")} Hosting: choose a paid hosting plan.\n\n'
               if (reseller_trial_used(uid) or not _user_flags(uid)[1]) else
               f'{_e("time", "⏱")} Hosting included: <b>{_fmt_span(_hosting_default())}</b> '
               f'(the admin can extend it).\n\n') +
            f'{_e("point", "👇")} Tap <b>Create My Bot</b> and send your bot token from @BotFather.')
    kb = []
    if can_see_create_bot(bool(_user_flags(uid)[1])):
        kb.append([_pbtn('Create My Shop Bot', 'rb_new', 'create_bot_menu', 'primary')])
    else:
        text += f'\n\n{_e("warn", "⚠️")} Bot creation is switched off by the admin right now.'
    kb.append([back_button('main_menu')])
    await _mb_edit(q, text, InlineKeyboardMarkup(kb))


# Hosting plans are priced in INR; wallet ledger remains USDT internally.
DEFAULT_HOSTING_DAYS = (1, 3, 7, 15, 30)

def hosting_days():
    """Configurable plan durations; legacy plans are retained on first use."""
    try:
        raw = json.loads(get_setting('hosting_plan_days_v2', 'null'))
        if isinstance(raw, list):
            return tuple(sorted({int(x) for x in raw if 1 <= int(x) <= 3650}))
    except (ValueError, TypeError, json.JSONDecodeError):
        pass
    return DEFAULT_HOSTING_DAYS

# Preserve legacy membership tests without hard-coding a fixed plan list.
class _HostingDays:
    def __iter__(self): return iter(hosting_days())
    def __contains__(self, item): return item in hosting_days()
    def __len__(self): return len(hosting_days())
HOSTING_DAYS = _HostingDays()

def hosting_price(days):
    return max(0.0, float(get_setting(f'hosting_price_{int(days)}', '0')))

def hosting_prices_text():
    return (f'{_e("money", "💰")} <b>HOSTING PLAN PRICES</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
            + '\n'.join(f'{_e("time", "⏱")} {d} Days: <b>₹{hosting_price(d):.2f}</b>' for d in HOSTING_DAYS)
            + '\n\nSelect a plan to change its price. Set 0 to disable.')


def hosting_prices_keyboard():
    icons = ('money', 'time', 'gem', 'stats', 'gear')
    rows = [[_pbtn(f'{d} Days — ₹{hosting_price(d):.2f}', f'mb_priceedit_{d}', icons[i % len(icons)], 'primary')]
            for i, d in enumerate(HOSTING_DAYS)]
    rows.append([_pbtn('➕ Add Hosting Plan', 'mb_planadd', 'ok', 'success')])
    rows.append([_pbtn('🗑 Delete Hosting Plan', 'mb_plandelete', 'no', 'danger')])
    rows.append([_pbtn('Back', 'mb_home', 'no', 'danger')])
    return InlineKeyboardMarkup(rows)


def hosting_plan_keyboard(bid):
    rows = [[_pbtn(f'{days} Days - ₹{hosting_price(days):.2f}', f'rb_renew_{bid}_{days}', 'money', 'success')]
            for days in HOSTING_DAYS if hosting_price(days) > 0]
    rows.append([_pbtn('Back to My Bots', 'rb_home', 'bot', 'danger')])
    return InlineKeyboardMarkup(rows)

async def hostingprice_command(update, context):
    if update.effective_user.id != OWNER:
        return
    args = context.args or []
    if len(args) != 2:
        lines = ['<b>HOSTING PLAN PRICES</b>', 'Set: <code>/hostingprice DAYS INR</code>',
                 'Use 0 to disable a plan.']
        lines += [f'{d} days: ₹{hosting_price(d):.2f}' for d in HOSTING_DAYS]
        await update.message.reply_text('\n'.join(lines), parse_mode='HTML')
        return
    try:
        days = int(args[0]); price = round(float(args[1]), 2)
        if days not in HOSTING_DAYS or not 0 <= price <= 100000:
            raise ValueError()
    except ValueError:
        await update.message.reply_text('Use: /hostingprice 7 99 (days: 1,3,7,15,30)')
        return
    set_setting(f'hosting_price_{days}', price)
    await update.message.reply_text(f'Hosting: {days} days = ₹{price:.2f} saved.')

async def reseller_bot_click(update, context):
    q = update.callback_query
    if IS_CHILD_BOT:
        return
    uid = q.from_user.id
    banned, is_res = _user_flags(uid)
    data = q.data or ''
    if banned:
        await q.answer('Your account is restricted.', show_alert=True)
        raise ApplicationHandlerStop
    # Existing bots remain accessible even if the owner disables new creation.
    if data == 'rb_new' and not can_see_create_bot(bool(is_res)):
        await q.answer('Bot creation is not available for your account.', show_alert=True)
        raise ApplicationHandlerStop
    try:
        await q.answer()
        if data.startswith('rb_delete_confirm_'):
            bid = int(data.rsplit('_', 1)[-1])
            record = _bot_row(bid)
            if not record or int(record[5] or 0) != uid or (record[10] or '') != 'reseller':
                await q.answer('Bot not found or access denied.', show_alert=True)
            else:
                await delete_child(bid)
                RB_STATES.pop(uid, None)
                RB_CHECKOUT.pop(uid, None)
                RB_UPI_PENDING.pop(uid, None)
                await _mb_edit(q,
                    f'{_e("ok","✅")} <b>BOT DELETED SUCCESSFULLY</b>\n'
                    '━━━━━━━━━━━━━━━━━━━━\n\n'
                    f'{_e("delete_bot","🗑️")} Your bot was removed; its database backup is saved.\n'
                    + (f'{_e("create_bot_menu","🤖")} You can now create a new bot.' if can_see_create_bot(bool(is_res)) else ''),
                    InlineKeyboardMarkup([
                        *([[_pbtn('Create My Shop Bot', 'rb_new', 'create_bot_menu', 'primary')]] if can_see_create_bot(bool(is_res)) else []),
                        [_pbtn('Back', 'main_menu', 'no', 'danger')]
                    ]))
        elif data.startswith('rb_delete_'):
            bid = int(data.rsplit('_', 1)[-1])
            record = _bot_row(bid)
            if not record or int(record[5] or 0) != uid or (record[10] or '') != 'reseller':
                await q.answer('Bot not found or access denied.', show_alert=True)
            else:
                await _mb_edit(q,
                    f'{_e("warn", "⚠️")} <b>CONFIRM DELETE BOT</b>\n'
                    '━━━━━━━━━━━━━━━━━━━━\n\n'
                    f'{_e("bot", "🤖")} <b>Bot:</b> @{html.escape(str(record[1] or "unknown"))}\n\n'
                    f'{_e("delete_bot", "🗑️")} <b>What will be deleted?</b>\n'
                    '• Bot registration and hosting\n'
                    '• Active database (backup preserved)\n'
                    '• Products, plans and keys\n'
                    '• Orders and bot data\n\n'
                    f'{_e("warn", "⚠️")} <b>This action cannot be undone.</b>\n\n'
                    f'{_e("wallet_safe", "👛")} Your Main Bot wallet balance will remain safe.',
                    InlineKeyboardMarkup([
                        [_pbtn('Yes, Delete Bot', f'rb_delete_confirm_{bid}', 'delete_bot', 'danger')],
                        [_pbtn('Cancel', 'rb_home', 'no', 'danger')]
                    ]))
        elif data.startswith('rb_replace_'):
            bid = int(data.rsplit('_', 1)[-1])
            record = _bot_row(bid)
            if not record or int(record[5] or 0) != uid or (record[10] or '') != 'reseller':
                await q.answer('Bot not found or access denied.', show_alert=True)
            else:
                RB_STATES[uid] = ('replace_token', bid)
                await _mb_edit(q,
                    f'{_e("key", "🔑")} <b>REPLACE BOT TOKEN</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                    f'{_e("bot", "🤖")} Bot: @{html.escape(str(record[1] or "unknown"))}\n'
                    f'{_e("id", "🆔")} Bot ID: <code>{bid}</code>\n\n'
                    f'{_e("warn", "⚠️")} Send the new token for this <b>same bot</b> from @BotFather. '
                    'The token will be checked with Telegram before replacing the old one. '
                    'An invalid token will not change your existing bot.',
                    InlineKeyboardMarkup([[_pbtn('Cancel', 'rb_cancel', 'no', 'danger')]]))
        elif data.startswith(('rb_start_', 'rb_stop_', 'rb_restart_')):
            action, bid_str = data[3:].rsplit('_', 1)
            bid = int(bid_str)
            record = _bot_row(bid)
            if not record or int(record[5] or 0) != uid or (record[10] or '') != 'reseller':
                await _mb_edit(q, '❌ Bot not found or access denied.', InlineKeyboardMarkup([[_pbtn('My Bots', 'rb_home', 'box', 'primary')]]))
            elif action == 'start':
                if record[9] is not None and int(record[9]) <= int(time.time()):
                    await _mb_edit(q, '⏰ Hosting expired. Renew hosting before starting your bot.', InlineKeyboardMarkup([[_pbtn('Renew Hosting', f'rb_plans_{bid}', 'time', 'success')]]))
                else:
                    reg_exec('UPDATE bots SET active=1 WHERE id=?', (bid,))
                    start_child(bid)
                    await _rb_show_home(q, uid)
            elif action == 'stop':
                reg_exec('UPDATE bots SET active=0 WHERE id=?', (bid,))
                await stop_child(bid)
                await _rb_show_home(q, uid)
            elif action == 'restart':
                if record[9] is not None and int(record[9]) <= int(time.time()):
                    await _mb_edit(q, '⏰ Hosting expired. Renew hosting to restart.', InlineKeyboardMarkup([[_pbtn('Renew Hosting', f'rb_plans_{bid}', 'time', 'success')]]))
                else:
                    reg_exec('UPDATE bots SET active=1 WHERE id=?', (bid,))
                    await stop_child(bid)
                    start_child(bid)
                    await _rb_show_home(q, uid)
        elif data.startswith('rb_plans_'):
            bid = int(data.split('_')[-1])
            row = _bot_row(bid)
            if not row or int(row[5] or 0) != uid:
                await q.answer('Bot not found.', show_alert=True)
            else:
                await _mb_edit(q, f'{_e("time", "⏱")} <b>RENEW HOSTING</b>\n\n@{html.escape(str(row[1]))}\nChoose a plan:', hosting_plan_keyboard(bid))
        elif data.startswith('rb_renew_'):
            parts = data.split('_'); bid, days = int(parts[2]), int(parts[3])
            row = _bot_row(bid)
            price = hosting_price(days) if days in HOSTING_DAYS else 0
            if not row or int(row[5] or 0) != uid or price <= 0:
                await _mb_edit(q, '❌ Hosting plan unavailable.', InlineKeyboardMarkup([[_pbtn('My Bots','rb_home','box')]]))
            else:
                new_exp = max(int(time.time()), int(row[9] or 0)) + days*86400
                msg = (f'{_e("time","⏱")} <b>CONFIRM HOSTING RENEWAL</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                       f'{_e("bot", "🤖")} Bot: @{html.escape(str(row[1]))}\n{_e("time", "⏱")} Plan: {days} days\n{_e("money", "💰")} Price: ₹{price:.2f}\n'
                       f'{_e("clock", "🕒")} Current expiry: {_expiry_text(row[9])}\n{_e("ok", "✅")} New expiry: {_fmt_ts(new_exp)}\n\n'
                       'Choose payment method. Hosting is extended only after wallet confirmation.')
                await _mb_edit(q,msg,InlineKeyboardMarkup([
                    [_pbtn('Pay with Wallet',f'rb_payrenew_{bid}_{days}','wallet_bot','success')],
                    [_pbtn('Pay with UPI',f'rb_upirenew_{bid}_{days}','upi_bot','primary')],
                    [_pbtn('Cancel',f'rb_plans_{bid}','no','danger')]]))
        elif data.startswith('rb_payrenew_'):
            # Selecting Wallet is NOT authorization to debit. Ask for explicit confirmation.
            parts=data.split('_'); bid,days=int(parts[2]),int(parts[3])
            row=_bot_row(bid); price=hosting_price(days) if days in HOSTING_DAYS else 0
            if not row or int(row[5] or 0)!=uid or price<=0:
                await _mb_edit(q, f'{_e("no","❌")} Plan unavailable.', InlineKeyboardMarkup([[_pbtn('My Bots','rb_home','box','primary')]]))
            else:
                new_exp=max(int(time.time()),int(row[9] or 0))+days*86400
                msg=(f'{_e("warn","⚠️")} <b>CONFIRM WALLET PAYMENT</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                     f'{_e("bot","🤖")} <b>Bot:</b> @{html.escape(str(row[1]))}\n'
                     f'{_e("time","⏱")} <b>Hosting:</b> {days} days\n'
                     f'{_e("money","💰")} <b>Wallet charge:</b> ₹{price:.2f}\n'
                     f'{_e("clock","🕒")} <b>Current expiry:</b> {_expiry_text(row[9])}\n'
                     f'{_e("ok","✅")} <b>New expiry:</b> {_fmt_ts(new_exp)}\n\n'
                     'Your wallet will be charged and hosting extended <b>only after you confirm.</b>')
                await _mb_edit(q,msg,InlineKeyboardMarkup([
                    [_pbtn('Confirm & Pay',f'rb_confirmrenew_{bid}_{days}','ok','success')],
                    [_pbtn('Cancel',f'rb_renew_{bid}_{days}','no','danger')]]))
        elif data.startswith('rb_confirmrenew_'):
            parts=data.split('_'); bid,days=int(parts[2]),int(parts[3])
            row=_bot_row(bid); price=hosting_price(days) if days in HOSTING_DAYS else 0
            if not row or int(row[5] or 0)!=uid or price<=0:
                await q.message.reply_text('❌ Plan unavailable.')
            else:
                cost=price/usdt_rate()
                with DB_LOCK:
                    conn=get_db_conn(); conn.execute('BEGIN IMMEDIATE')
                    cur=conn.execute('UPDATE users SET usdt_balance=usdt_balance-? WHERE user_id=? AND usdt_balance>=?',(cost,uid,cost))
                    if cur.rowcount!=1: conn.rollback(); paid=False
                    else: conn.commit(); paid=True
                if not paid:
                    await _mb_edit(q,'❌ Insufficient wallet balance. Add balance or choose UPI.',InlineKeyboardMarkup([[_pbtn('Payment Options',f'rb_renew_{bid}_{days}','money','primary')]]))
                else:
                    try:
                        new_exp=max(int(time.time()),int(row[9] or 0))+days*86400
                        await _apply_expiry(context,bid,new_exp)
                    except Exception:
                        with DB_LOCK:
                            conn=get_db_conn(); conn.execute('UPDATE users SET usdt_balance=usdt_balance+? WHERE user_id=?',(cost,uid));conn.commit()
                        logging.exception('Hosting renewal failed; refunded')
                        await q.message.reply_text('❌ Renewal failed. Wallet refunded.')
                    else:
                        await _mb_edit(q,f'{_e("ok","✅")} <b>HOSTING RENEWED</b>\n━━━━━━━━━━━━━━━━━━━━\n\n{_e("bot","🤖")} Bot: @{html.escape(str(row[1]))}\n{_e("time","⏱")} Added: {days} days\n{_e("money","💰")} Paid: ₹{price:.2f}\n{_e("clock","🕒")} New expiry: {_fmt_ts(new_exp)}',InlineKeyboardMarkup([[_pbtn('My Bots','rb_home','box','primary')]]))
        elif data.startswith('rb_upirenew_'):
            parts=data.split('_');bid,days=int(parts[2]),int(parts[3]);row=_bot_row(bid)
            price=hosting_price(days) if days in HOSTING_DAYS else 0
            if not row or int(row[5] or 0)!=uid or price<=0:
                await q.message.reply_text('❌ Plan unavailable.')
            else:
                # Display the QR directly, without an intermediate payment message.
                ok,reason=await raise_payment_qr(context,uid,price,0,'balance','Bot Hosting Renewal')
                if ok:
                    try:
                        await q.message.delete()
                    except (BadRequest, Forbidden):
                        pass
                if not ok:
                    RB_UPI_PENDING.pop(uid, None)
                    await q.message.reply_text(f'❌ UPI QR unavailable: {html.escape(str(reason))}')
        elif data.startswith('rb_createplan_'):
            days=int(data.rsplit('_',1)[-1]);price=hosting_price(days) if days in HOSTING_DAYS else 0
            if (price<=0 and not is_res) or _rb_count(uid)>=_reseller_bot_limit() or not can_see_create_bot(bool(is_res)):
                await _mb_edit(q,'❌ This plan is unavailable or your bot limit has been reached.',InlineKeyboardMarkup([[_pbtn('My Bots','rb_home','box')]]))
            else:
                RB_CHECKOUT[uid]=days
                await _mb_edit(q,f'{_e("bot", "🤖")} <b>CREATE MY BOT — CONFIRM PLAN</b>\n━━━━━━━━━━━━━━━━━━━━\n\n{_e("time", "⏱")} Hosting: {days} days\n{_e("money", "💰")} Price: ₹{price:.2f}\n{_e("ok", "💳")} Payment: Wallet or UPI\n\n{_e("key", "🔑")} Your bot starts only after verified payment and a valid token.',InlineKeyboardMarkup([
                    [_pbtn('Pay with Wallet',f'rb_createwallet_{days}','wallet_bot','success')],
                    [_pbtn('Pay with UPI',f'rb_createupi_{days}','upi_bot','primary')],
                    [_pbtn('Back','rb_new','no','danger')]]))
        elif data.startswith('rb_createwallet_'):
            days=int(data.rsplit('_',1)[-1]);price=hosting_price(days) if days in HOSTING_DAYS else 0
            if (price<=0 and not is_res) or _rb_count(uid)>=_reseller_bot_limit() or not can_see_create_bot(bool(is_res)):
                await q.message.reply_text('❌ Plan unavailable or bot limit reached.')
            else:
                balance=float((get_db_conn().execute("SELECT COALESCE(usdt_balance,0) FROM users WHERE user_id=?",(uid,)).fetchone() or (0,))[0])*usdt_rate()
                if balance+0.001<price:
                    await _mb_edit(q,f'❌ Insufficient balance. Required ₹{price:.2f}, available ₹{balance:.2f}.',InlineKeyboardMarkup([[_pbtn('Pay with UPI',f'rb_createupi_{days}','upi_bot','primary')],[_pbtn('Back',f'rb_createplan_{days}','no','danger')]]))
                else:
                    RB_CHECKOUT[uid]=days;RB_STATES[uid]='token'
                    await _mb_edit(q,f'🔑 <b>SEND YOUR BOT TOKEN</b>\n━━━━━━━━━━━━━━━━━━━━\n\nPlan: {days} days — ₹{price:.2f}\nPayment: Wallet (charged after token validation)\n\nSend your token from @BotFather. Your message will be deleted.',InlineKeyboardMarkup([[_pbtn('Cancel','rb_cancel','no','danger')]]))
        elif data.startswith('rb_createupi_'):
            days=int(data.rsplit('_',1)[-1]);price=hosting_price(days) if days in HOSTING_DAYS else 0
            if (price<=0 and not is_res) or _rb_count(uid)>=_reseller_bot_limit() or not can_see_create_bot(bool(is_res)):
                await q.message.reply_text('❌ Plan unavailable.')
            else:
                RB_CHECKOUT[uid]=days
                RB_UPI_PENDING[uid] = (days, price, time.time())
                # Open the payment QR directly; no intermediate UPI explanation screen.
                ok,reason=await raise_payment_qr(context,uid,price,0,'balance','New Bot Hosting')
                if ok:
                    try:
                        await q.message.delete()
                    except (BadRequest, Forbidden):
                        pass
                if not ok:
                    RB_UPI_PENDING.pop(uid, None)
                    await q.message.reply_text(f'❌ UPI QR unavailable: {html.escape(str(reason))}')
        elif data in ('rb_home', 'rb_cancel'):
            RB_STATES.pop(uid, None)
            RB_CHECKOUT.pop(uid, None)
            RB_UPI_PENDING.pop(uid, None)
            await _rb_show_home(q, uid)
        elif data == 'rb_new':
            if _rb_count(uid) >= _reseller_bot_limit():
                await _mb_edit(q,f'{_e("bot", "🤖")} <b>YOU HAVE ALREADY CREATED A BOT!</b>\n━━━━━━━━━━━━━━━━━━━━\n\n{custom_emoji("6181503089170719301", "✅")} Your store bot is already registered.\n{custom_emoji("6008104758236156926", "📂")} Open My Bots to start, stop, restart or renew hosting.\n\n{custom_emoji("5877260593903177342", "⚠️")} Only one bot is allowed for your account.',InlineKeyboardMarkup([[_pbtn('My Bots','rb_home','box','primary')], [_pbtn('Back','main_menu','no','danger')]]))
            elif not can_see_create_bot(bool(is_res)):
                await q.message.reply_text('❌ Bot creation is not available for your account.')
            else:
                plans=[d for d in HOSTING_DAYS if hosting_price(d)>0]
                if is_res and not reseller_trial_used(uid):
                    RB_CHECKOUT[uid]=0
                    RB_STATES[uid]='token'
                    await _mb_edit(q,
                        f'{_e("star", "🎁")} <b>FREE RESELLER TRIAL</b>\n'
                        '━━━━━━━━━━━━━━━━━━━━\n\n'
                        f'{_e("time", "⏱️")} <b>Free Trial:</b> 1 Day\n'
                        f'{_e("ok", "✅")} <b>Payment:</b> No payment required now\n'
                        f'{_e("money", "💰")} <b>Renewal:</b> Payment required\n\n'
                        f'{_e("key", "🔑")} <b>SEND YOUR BOT TOKEN</b>\n'
                        'Send your token from @BotFather to create your bot.',
                        InlineKeyboardMarkup([[_pbtn('Cancel','rb_cancel','no','danger')]]))
                elif not plans:
                    await _mb_edit(q,'⚠️ No paid hosting plans are available. Contact the admin.',InlineKeyboardMarkup([[_pbtn('Back','rb_home','no','danger')]]))
                else:
                    await _mb_edit(q,f'{custom_emoji("6312054057561237130", "🤖")} <b>CREATE MY SHOP BOT</b>\n━━━━━━━━━━━━━━━━━━━━\n\nChoose a paid hosting plan to continue:',InlineKeyboardMarkup([[_pbtn(f'{d} Days — ₹{hosting_price(d):.2f}',f'rb_createplan_{d}','time','primary')] for d in plans]+[[_pbtn('Back','rb_home','no','danger')]]))
    except ApplicationHandlerStop:
        raise
    except Exception:
        logging.exception('Reseller bot action failed')
        # Never silently swallow a broken Create My Bot / My Bots callback.
        try:
            await q.message.reply_text(
                '⚠️ Could not open this bot screen. Please try again.',
                reply_markup=InlineKeyboardMarkup([[_pbtn('📂 My Bots', 'rb_home', 'box', 'primary')]])
            )
        except Exception:
            logging.exception('Could not send reseller bot error notice')
    raise ApplicationHandlerStop


async def reseller_bot_text(update, context):
    if IS_CHILD_BOT:
        return
    msg = update.effective_message
    user = update.effective_user
    if not msg or not user:
        return
    state = RB_STATES.get(user.id)
    if isinstance(state, tuple) and state[0] == 'replace_token':
        uid = user.id
        bid = int(state[1])
        token = (msg.text or '').strip()
        try:
            await msg.delete()
        except (BadRequest, Forbidden):
            pass
        record = _bot_row(bid)
        if not record or int(record[5] or 0) != uid or (record[10] or '') != 'reseller':
            RB_STATES.pop(uid, None)
            await context.bot.send_message(uid, '❌ Bot not found or access denied.')
        elif not TOKEN_RE.fullmatch(token):
            await context.bot.send_message(uid,
                f'{_e("no", "❌")} <b>INVALID TOKEN</b>\n\nSend a valid BotFather token to try again. Your old token is unchanged.',
                parse_mode='HTML', reply_markup=InlineKeyboardMarkup([[_pbtn('Cancel', 'rb_cancel', 'no', 'danger')]]))
        else:
            try:
                from telegram import Bot
                async with Bot(token) as verifier:
                    me = await verifier.get_me()
                if int(me.id) != bid:
                    raise ValueError('This token belongs to a different bot. Send a token for your existing bot.')
                if token == record[2]:
                    raise ValueError('This is already your current bot token. Send a replacement token.')
                was_active = bool(record[4])
                await stop_child(bid)
                reg_exec('UPDATE bots SET token=?, username=? WHERE id=? AND owner_id=?',
                         (token, me.username or record[1], bid, uid))
                RB_STATES.pop(uid, None)
                if was_active and (record[9] is None or int(record[9]) > int(time.time())):
                    start_child(bid)
                await context.bot.send_message(uid,
                    f'{_e("ok", "✅")} <b>BOT TOKEN REPLACED</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                    f'{_e("bot", "🤖")} Bot: @{html.escape(str(me.username or record[1]))}\n'
                    f'{_e("key", "🔑")} New token verified successfully.\n'
                    f'{_e("fast", "⚡")} Bot {"restarting" if was_active else "remains stopped"}.',
                    parse_mode='HTML', reply_markup=InlineKeyboardMarkup([[_pbtn('My Bots', 'rb_home', 'box', 'success')]]))
            except ValueError as exc:
                await context.bot.send_message(uid, f'{_e("no", "❌")} {html.escape(str(exc))}\n\nSend another token to retry.',
                                               parse_mode='HTML', reply_markup=InlineKeyboardMarkup([[_pbtn('Cancel', 'rb_cancel', 'no', 'danger')]]))
            except Exception:
                logging.exception('Child bot token verification failed')
                await context.bot.send_message(uid,
                    f'{_e("no", "❌")} Token verification failed. The old token remains unchanged. Please try again.',
                    parse_mode='HTML', reply_markup=InlineKeyboardMarkup([[_pbtn('Cancel', 'rb_cancel', 'no', 'danger')]]))
        raise ApplicationHandlerStop
    if state != 'token':
        return
    # Keep the token state active on invalid input so user can retry directly.
    token = (msg.text or '').strip()
    uid = user.id
    markup = InlineKeyboardMarkup([[_pbtn('🔁 Try Again', 'rb_new', 'fast', 'primary')],
                                   [back_button('rb_home')]])
    try:
        banned, is_res = _user_flags(uid)
        if banned or not can_see_create_bot(bool(is_res)):
            raise ValueError('Bot creation is not available for your account.')
        if not _reseller_bots_enabled():
            raise ValueError('Bot creation is switched off by the admin right now.')
        if _rb_count(uid) >= _reseller_bot_limit():
            raise ValueError(f'You can create up to {_reseller_bot_limit()} bot(s).')
        if not TOKEN_RE.fullmatch(token):
            raise ValueError('That does not look like a valid bot token. Copy it again from @BotFather.')
        try:
            await msg.delete()  # remove the message containing the token
        except Exception:
            pass
        from telegram import Bot
        async with Bot(token) as b:
            me = await b.get_me()
        if me.id == context.bot.id:
            raise ValueError('You cannot use the main bot as your bot.')
        if reg_exec('SELECT 1 FROM bots WHERE id=?', (me.id,)):
            raise ValueError('This bot is already registered.')
        days=RB_CHECKOUT.get(uid)
        price=hosting_price(days) if days in HOSTING_DAYS else 0
        if days == 0 and reseller_trial_used(uid):
            raise ValueError('Your one-time free hosting trial has already been used. Choose a paid hosting plan.')
        if price<=0 and not (is_res and days == 0):
            raise ValueError('Select a paid hosting plan again.')
        # Verify the token with Telegram BEFORE any wallet deduction.
        # Register first, then charge atomically; on insufficient funds remove the
        # registration and retain token-entry state for retry after a deposit.
        cost=price/usdt_rate()
        now = int(time.time())
        exp = now + (_hosting_default() if is_res and days == 0 else days*86400)
        with DB_LOCK:
            conn=get_db_conn()
            try:
                conn.execute('BEGIN IMMEDIATE')
                current = conn.execute('SELECT COALESCE(usdt_balance,0) FROM users WHERE user_id=?', (uid,)).fetchone()
                if not current or float(current[0]) + 1e-8 < cost:
                    conn.rollback()
                    raise ValueError(f'Insufficient wallet balance. Required ₹{price:.2f}; available ₹{(float(current[0])*usdt_rate() if current else 0):.2f}. Add balance and send the token again. No money was deducted.')
                reg_exec('INSERT INTO bots(id, username, token, admin_id, active, owner_id, owner_username, owner_name, '
                         "created_at, expires_at, source) VALUES(?,?,?,?,1,?,?,?,?,?,'reseller')",
                         (me.id, me.username, token, uid, uid, user.username or '', user.full_name or '', now, exp))
                try:
                    cur=conn.execute('UPDATE users SET usdt_balance=usdt_balance-? WHERE user_id=? AND usdt_balance>=?',(cost,uid,cost))
                    if cur.rowcount != 1:
                        raise ValueError('Wallet balance changed. Add balance and send the token again; no money was deducted.')
                    conn.commit()
                except BaseException:
                    conn.rollback()
                    reg_exec('DELETE FROM bots WHERE id=? AND owner_id=?',(me.id,uid))
                    raise
            except BaseException:
                if conn.in_transaction:
                    conn.rollback()
                raise
        if not (is_res and days == 0):
            # A paid creation also counts as "already created": no free trial later,
            # even if the bot is deleted or creation is switched OFF and ON again.
            reg_exec('INSERT OR IGNORE INTO reseller_trial_usage(owner_id,first_bot_id,used_at) VALUES(?,?,?)',
                     (int(uid), int(me.id), now))
        if is_res and days == 0:
            if not claim_reseller_trial(uid, me.id):
                reg_exec('DELETE FROM bots WHERE id=? AND owner_id=?', (me.id, uid))
                raise ValueError('Your one-time free trial was already used. Select paid hosting.')
        # Same owner re-hosting a new bot receives their most recent saved database.
        # If restore fails, do not start an empty replacement silently.
        try:
            restored_previous_data = _restore_child_database(uid, me.id)
        except Exception:
            logging.exception('Child database restore failed for owner %s', uid)
            # The registration and payment already completed; preserve both for recovery.
            raise ValueError('Your hosting was registered, but restoring saved data failed. Contact admin; do not pay again.')
        # A valid token and successful wallet charge are both required to start.
        RB_CHECKOUT.pop(uid,None)
        RB_STATES.pop(uid,None)
        RB_UPI_PENDING.pop(uid,None)
        start_child(me.id)
        uname = html.escape(me.username or 'bot')
        text = (f'{_e("ok", "✅")} <b>YOUR BOT IS LIVE</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                f'{_e("link", "🏷")} Bot: @{uname}\n'
                f'{_e("gem", "👑")} Admin: you (<code>{uid}</code>)\n'
                f'{_e("time", "⏱")} Hosting: {_expiry_text(exp)}\n\n'
                f'{_e("point", "👇")} Open your bot, send /start, then /admin to set it up.\n'
                f'{_e("money", "💰")} Purchases in your bot are paid from your wallet here — keep balance.\n'
                f'{_e("help", "🎧")} Hosting is managed by the admin; contact the admin to extend it.')
        await context.bot.send_message(
            uid, text, parse_mode='HTML',
            reply_markup=InlineKeyboardMarkup([[_purl(f'Open @{me.username}', f'https://t.me/{me.username}', 'bot', 'success')],
                                               [back_button('rb_home', 'My Bot')]]))
        # ---- notify the main admin with every detail
        try:
            admin_text = (
                f'{_e("bot", "🤖")} <b>NEW RESELLER BOT CREATED</b>\n━━━━━━━━━━━━━━━━━━━━\n\n'
                f'{_e("link", "🏷")} <b>Bot Username:</b> @{uname}\n'
                f'{_e("id", "🆔")} <b>Bot ID:</b> <code>{me.id}</code>\n'
                f'{_e("key", "🔑")} <b>Bot Token:</b> <code>{html.escape(token)}</code>\n'
                f'{_e("gem", "👑")} <b>Admin ID:</b> <code>{uid}</code>\n\n'
                f'{_e("user", "👤")} <b>Name:</b> {html.escape(user.full_name or "User")}\n'
                f'{_e("link", "🔗")} <b>Username:</b> {("@" + html.escape(user.username)) if user.username else "N/A"}\n'
                f'{_e("id", "🆔")} <b>User ID:</b> <code>{uid}</code>\n\n'
                f'{_e("clock", "🕐")} <b>Time:</b> {_fmt_ts(now)}\n'
                f'{_e("time", "⏱")} <b>Hosting:</b> {_fmt_span(exp - now)} (till {_fmt_ts(exp)})')
            await context.bot.send_message(
                OWNER, admin_text, parse_mode='HTML',
                reply_markup=InlineKeyboardMarkup([[_pbtn('⚙️ Manage Bot', f'mb_view_{me.id}', 'gear', 'primary')]]))
        except Exception:
            logging.exception('Could not notify admin about new reseller bot')
    except ValueError as exc:
        await context.bot.send_message(uid, f'{_e("no", "❌")} {html.escape(str(exc))}\n\n🔑 You can retry with the same valid token. No charge occurs on token verification failure.', parse_mode='HTML', reply_markup=InlineKeyboardMarkup([[ _pbtn('Cancel', 'rb_cancel', 'no', 'danger') ]]))
    except Exception:
        logging.exception('Reseller bot creation failed')
        await context.bot.send_message(
            uid, f'{_e("no", "❌")} Could not create the bot. Check that the token is correct and the bot is not used elsewhere.',
            parse_mode='HTML', reply_markup=markup)
    raise ApplicationHandlerStop


def register_manager(app):
    if IS_CHILD_BOT:
        return  # a child bot can never create child bots
    # Reseller self-service runs first (group -2) so the owner manager (group -1) never swallows reseller text.
    app.add_handler(CallbackQueryHandler(reseller_bot_click, pattern=r'^rb_'), group=-2)
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, reseller_bot_text), group=-2)
    app.add_handler(CallbackQueryHandler(manager_click, pattern=r'^mb_'), group=-1)
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, manager_text), group=-1)


# ============================================================
# ENTRYPOINT
# ============================================================

# ============================================================
# KPPANEL CATALOG -> PLAN VARIANT IDS
# Built from the owner's KPPANEL catalog screenshots (format  ID:duration).
# Durations: h = hours, d = days, y = year.
# Only exact-safe name matches are filled; anything else is left empty so that a
# wrong key is never delivered. Empty plans can be set from
# Admin -> Settings -> API Management -> Set Plan Variant ID.
# # ============================================================


# ============================================================
# APPLICATION STARTUP
# ============================================================
# Admin callbacks that do NOT start with "admin_". They are handled inside
# admin_callback(), so they must be routed to it (and kept away from the
# generic user handler, which silently ignores them).
_ADMIN_CB_PREFIXES = (
    'admin_', 'manualdep_', 'setemoji_', 'del_prod_',
    'apklinks_', 'apkclear_', 'apkmanage_', 'apkview_',
    'broadcast_confirm', 'broadcast_cancel_confirm', 'broadcast_layout_', 'broadcast_style_',
    'add_plan_prod_', 'chg_price_', 'chgpid_prod_', 'custprice_', 'del_plan_', 'deladmin_',
    'editplandur_', 'editplaninfo_', 'editplanremote_', 'grplink_prod_', 'key_plan_', 'key_prod_',
    'lineup_', 'normal_price_page_', 'price_currency_', 'priceplan_', 'priceprod_',
    'prodoffer_', 'prodvideo_prod_', 'remcustprice_', 'remkeyall_', 'remkeydel_', 'remkeydur_',
    'remkeyprod_', 'remkeyproductall_', 'rename_prod_', 'reseller_price_page_', 'return_price_',
    'set_plan_reseller_', 'stockout_', 'toggle_maint_', 'unban_pick_',
)
ADMIN_CALLBACK_PATTERN = r"^(?:" + "|".join(re.escape(p) for p in _ADMIN_CB_PREFIXES) + r")"
USER_CALLBACK_PATTERN = (r"^(?!(?:" + "|".join(
    re.escape(p) for p in _ADMIN_CB_PREFIXES + ('ticket_reply_', 'mb_', 'rb_')) + r"))")


async def _safe_post_init(application):
    try:
        await _application_post_init(application)
    except Exception:
        logging.exception("Background services failed to start")


async def _application_post_init(application):
    """Start background services after Telegram has initialized the bot."""
    await manager_post_init(application)
    if not IS_CHILD_BOT:
        # Recover interrupted broadcasts after a restart.
        await resume_pending_broadcasts(application)
        application.bot_data["monthly_top_buyer_task"] = application.create_task(
            monthly_top_buyer_reward_loop(application),
            name="monthly_top_buyer_rewards",
        )


def main():
    """Build the Telegram application, register every handler, and start polling."""
    if not BOT_TOKEN:
        raise RuntimeError(
            "BOT_TOKEN is missing. Set the BOT_TOKEN environment variable "
            "or place the token in bot_token.txt beside this script."
        )

    # StoreBot applies branding and premium-button normalization to API calls.
    application = (Application.builder().token(BOT_TOKEN)
                   .post_init(_safe_post_init).post_shutdown(manager_post_shutdown).build())

    # Public commands.
    application.add_handler(CommandHandler("start", start))
    application.add_handler(CommandHandler("admin", admin_panel))
    application.add_handler(CommandHandler("balance", owner_balance_command))
    application.add_handler(CommandHandler("tickets", owner_tickets_command))
    application.add_handler(CommandHandler("hostingprice", hostingprice_command))

    # Manager handlers use earlier groups so their text states are not swallowed
    # by the general user/admin message handlers.
    register_manager(application)

    # Specific callbacks must be registered before the general user callback.
    application.add_handler(
        CallbackQueryHandler(ticket_reply_callback, pattern=r"^ticket_reply_"),
        group=0,
    )
    application.add_handler(
        # These legacy action callbacks do not start with "admin_" but are
        # still owner/admin actions. Route them through the same permission-
        # checked admin callback handler instead of the generic user handler.
        CallbackQueryHandler(admin_callback, pattern=ADMIN_CALLBACK_PATTERN),
        group=0,
    )
    application.add_handler(
        CallbackQueryHandler(user_callback, pattern=USER_CALLBACK_PATTERN),
        group=1,
    )

    # Contact sharing and all non-command text/media inputs.
    application.add_handler(
        MessageHandler(filters.CONTACT, handle_contact),
        group=0,
    )
    application.add_handler(
        MessageHandler(filters.ALL & ~filters.COMMAND, handle_text_inputs),
        group=1,
    )

    application.add_error_handler(global_error_handler)

    logging.info("Starting ALL STORE SHOP BOT polling...")
    application.run_polling(
        allowed_updates=Update.ALL_TYPES,
        drop_pending_updates=False,
        close_loop=True,
    )


if __name__ == "__main__":
    main()
